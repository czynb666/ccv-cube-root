import CCV.SeriesDag.GraphDepth

namespace CCV.BooleanGraph

open Replay

/-- Copy all lanes, including unreachable gates. A copy reads only the
preceding layer, without testing graph reachability or computing gate depth. -/
def copy (n : Nat) : Nat → Gate → Gate
  | _, .lit b => .lit b
  | _, .inp j => .inp j
  | 0, .bin .. => .lit false
  | t+1, .bin op l r => .bin op (t*n+l) (t*n+r)

variable (C : Dag) {t i D : Nat}

private theorem coords (hi : i < C.size) (t : Nat) :
    (t*C.size+i)/C.size = t ∧ (t*C.size+i)%C.size = i := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.zero_lt_of_lt hi), Nat.div_eq_of_lt hi,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi, Nat.zero_add]
  exact ⟨rfl,rfl⟩

private theorem parts (h : i < (D+1)*C.size) :
    ∃ t j, t ≤ D ∧ j < C.size ∧ i = t*C.size+j := by
  have pos : 0 < C.size := Nat.pos_of_ne_zero fun he => by simp [he] at h
  refine ⟨i/C.size,i%C.size,Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul pos).mpr h),
    Nat.mod_lt _ pos,?_⟩
  rw [Nat.mul_comm, Nat.div_add_mod]

def layers (D : Nat) : Dag where
  size := (D+1)*C.size
  inputs := C.inputs
  gate i := copy C.size (i/C.size) (C.gate (i%C.size))
  wf := by
    intro k hk
    obtain ⟨u,j,_,hj,rfl⟩ := parts C hk
    rw [(coords C hj u).1,(coords C hj u).2]
    cases he : C.gate j with
    | lit => trivial
    | inp => exact C.inp_lt hj he
    | bin op l r =>
      cases u with
      | zero => trivial
      | succ u =>
        have h := C.bin_lt_size hj he
        rw [Nat.succ_mul]
        simp only [copy, Gate.Valid]
        omega

theorem lookup (D t : Nat) (hi : i < C.size) :
    (layers C D).gate (t*C.size+i) = copy C.size t (C.gate i) := by
  change copy C.size _ _ = _
  rw [(coords C hi t).1, (coords C hi t).2]

theorem simulation (xs : List Bool) (ht : t ≤ D) (hi : i < C.size) :
    (layers C D).depth (t*C.size+i) ≤ t ∧
    (C.depth i ≤ t → (layers C D).eval xs (t*C.size+i) = C.eval xs i) := by
  induction t generalizing i with
  | zero =>
    have hk : 0*C.size+i < (layers C D).size := Sharing.lane_bound (Nat.lt_succ_of_le ht) hi
    rw [Dag.depth_eq _ hk, Dag.eval_eq _ xs hk, lookup C D 0 hi]
    cases e : C.gate i with
    | lit b => exact ⟨Nat.le_refl _,fun _ => (C.eval_lit xs hi e).symm⟩
    | inp j => exact ⟨Nat.le_refl _,fun _ => (C.eval_inp xs hi e).symm⟩
    | bin op l r =>
      rw [C.depth_bin hi e]
      exact ⟨Nat.le_refl _,fun h => False.elim (Nat.not_succ_le_zero _ h)⟩
  | succ t ih =>
    have hk : (t+1)*C.size+i < (layers C D).size := Sharing.lane_bound (Nat.lt_succ_of_le ht) hi
    rw [Dag.depth_eq _ hk, Dag.eval_eq _ xs hk, lookup C D _ hi]
    cases e : C.gate i with
    | lit b => exact ⟨Nat.zero_le _,fun _ => (C.eval_lit xs hi e).symm⟩
    | inp j => exact ⟨Nat.zero_le _,fun _ => (C.eval_inp xs hi e).symm⟩
    | bin op l r =>
      have h := C.bin_lt_size hi e
      have hl := ih (Nat.le_of_succ_le ht) h.1
      have hr := ih (Nat.le_of_succ_le ht) h.2
      rw [C.depth_bin hi e, C.eval_bin xs hi e, copy, Gate.fold, Gate.fold]
      refine ⟨Nat.succ_le_succ (Nat.max_le.mpr ⟨hl.1,hr.1⟩),fun h => ?_⟩
      rw [hl.2 (by omega), hr.2 (by omega)]

def height (d : Nat) := min d C.size
def bounded (d : Nat) := layers C (height C d)
def pin (d i : Nat) := height C d * C.size+i

theorem bounded_depth {d : Nat} (hi : i < (bounded C d).size) : (bounded C d).depth i ≤ d := by
  obtain ⟨t,j,ht,hj,rfl⟩ := parts (D := height C d) C hi
  exact Nat.le_trans (simulation C [] ht hj).1 (Nat.le_trans ht (Nat.min_le_left _ _))

theorem pin_spec {d : Nat} (hi : i < C.size) (hd : C.depth i ≤ d) :
    pin C d i < (bounded C d).size ∧
    ∀ xs, (bounded C d).eval xs (pin C d i) = C.eval xs i := by
  refine ⟨Sharing.lane_bound (Nat.lt_succ_self (height C d)) hi, fun xs => ?_⟩
  exact (simulation C xs (Nat.le_refl (height C d)) hi).2
    (Nat.le_min.mpr ⟨hd,Nat.le_of_lt (C.depth_lt_size hi)⟩)

open SeriesDag.Encoded RowLayout Model

def net (w n m cap : Nat) := bounded (graph w n m cap) (depthBound w n m cap)
def out (w n m cap : Nat) := pin (graph w n m cap) (depthBound w n m cap)

private theorem size_bound {k L : Nat} (d : Nat) (hs : C.size ≤ (L+2)^k) :
    (bounded C d).size ≤ (L+2)^(k+1+k) := by
  have hh : height C d ≤ C.size := Nat.min_le_right _ _
  have hp : 0 < (L+2)^k := Nat.pow_pos (by omega)
  have hm := Nat.mul_le_mul_left ((L+2)^k) (by omega : 2 ≤ L+2)
  change (height C d+1)*C.size ≤ _
  rw [Nat.pow_add, Nat.pow_succ]
  exact Nat.mul_le_mul (by omega) hs

private theorem bounds {k L d u : Nat} (hlen : C.inputs = L) (hs : C.size ≤ (L+2)^k)
    (hd : d ≤ u) :
    (bounded C d).inputs = L ∧ (bounded C d).size ≤ (L+2)^(k+1+k) ∧
      ∀ i, i < (bounded C d).size → (bounded C d).depth i ≤ u :=
  ⟨hlen, size_bound C d hs, fun _ hi => Nat.le_trans (bounded_depth C hi) hd⟩

theorem budget : ∃ k, ∀ w n m cap,
    let L := inputs w n m
    let A := net w n m cap
    A.inputs = L ∧ A.size ≤ (L+2)^k ∧ ∀ i, i < A.size →
      A.depth i ≤ (4097 * Capacity.blocks cap) * (depthFactor * sizeBits L ^ 3) := by
  obtain ⟨k,hk⟩ := graph_polynomial
  refine ⟨k+1+k,?_⟩
  intro w n m cap L A
  exact bounds (graph w n m cap) (graph_size w n m cap).1 (hk w n m cap) (graph_depth w n m cap)

def outputs (w n m cap : Nat) (xs : List Bool) (p : Nat) : Option Bool :=
  let y := (net w n m cap).eval xs
  let a := out w n m cap
  if p < 2*n ∧ y (a (present w n m p)) = true then some (y (a (values w n m cap p))) else none

def solve (w n cap : Nat) (desc ext : List Bool) : Option (Nat → Option Bool) :=
  let m := ext.length
  let xs := desc ++ ext
  if desc.length = n * Encoding.stride w ∧
    (net w n m cap).eval xs (out w n m cap (flag w n m)) = true then
    some (outputs w n m cap xs)
  else none

theorem pins (w n m cap : Nat) :
    let A := net w n m cap
    let a := out w n m cap
    a (flag w n m) < A.size ∧ ∀ p, p < 2*n →
      a (present w n m p) < A.size ∧ a (values w n m cap p) < A.size := by
  obtain ⟨hf,hp,hv⟩ := graph_outputs w n m cap
  exact ⟨(pin_spec _ hf.1 hf.2).1, fun p h =>
    ⟨(pin_spec _ (hp p h).1 (hp p h).2).1,(pin_spec _ (hv p h).1 (hv p h).2).1⟩⟩

theorem solve_eq (w n cap : Nat) (desc ext : List Bool) :
    solve w n cap desc ext = SeriesDag.Encoded.read w n cap desc ext := by
  obtain ⟨hf,hp,hv⟩ := graph_outputs w n ext.length cap
  have he : outputs w n ext.length cap (desc ++ ext) =
      SeriesDag.Encoded.ports w n ext.length cap (desc ++ ext) := by
    funext p
    by_cases h : p < 2*n
    · simp only [outputs, net, out, SeriesDag.Encoded.ports,
        (pin_spec _ (hp p h).1 (hp p h).2).2, (pin_spec _ (hv p h).1 (hv p h).2).2]
    · simp [outputs, SeriesDag.Encoded.ports,h]
  simp only [solve, SeriesDag.Encoded.read, he, net, out, (pin_spec _ hf.1 hf.2).2]

theorem solve_iff (w n cap : Nat) (desc ext : List Bool) (result : Nat → Option Bool) :
    solve w n cap desc ext = some result ↔
      ∃ gs, Encoding.decodeBits w n desc = some gs ∧ Encoding.Inputs ext.length gs ∧
        gs.countP BGate.isCmp ≤ cap ∧ ∃ s, bRun (Encoding.codeInput ext) gs = some s ∧ s.out = result := by
  rw [solve_eq, read_iff]

theorem reject_iff (w n cap : Nat) (desc ext : List Bool) :
    solve w n cap desc ext = none ↔
      (desc.length ≠ n * Encoding.stride w ∨
        ∃ i, i < n ∧ (Encoding.readRow w i (Encoding.codeInput desc)).Malformed) ∨
      ∃ gs, Encoding.decodeBits w n desc = some gs ∧
        (¬ Encoding.Inputs ext.length gs ∨ cap < gs.countP BGate.isCmp ∨
          bRun (Encoding.codeInput ext) gs = none) := by
  rw [solve_eq, read_eq, IntegerValue.evaluate_eq, BooleanInput.reject_iff]

#print axioms simulation
#print axioms budget
#print axioms pins
#print axioms solve_iff
#print axioms reject_iff

end CCV.BooleanGraph
