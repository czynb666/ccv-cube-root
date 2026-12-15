import CCV.Generator.Template
import CCV.Generator.ParamMod
import CCV.Generator.Drive

namespace CCV.Generator.Stencil

open CCV.Replay CCV.Sharing CCV.Words Address

/-- Port 0 is the previous row in this column (the input in the first
    row). Port `j+1` is the original input at cyclic displacement `j`. -/
def port (n u : Nat) : Bus
  | 0 => u
  | j+1 => (u+j) % n

def layers (e : Expr) (n : Nat) := Template.layout n e.depth e (port n)
def family (e : Expr) (n : Nat) := (layers e n).dag (sizeBits n)

def atWire (h : Nat) : Cmd :=
  Param.Rel.lt.branch fun low => if low then .skip else
    .seq Param.sub (Template.localAddr (slots h) (slots h-1))

def cyclic (j : Nat) : Cmd :=
  .seq Param.remainder (Unary.copies (.seq Unary.inc Param.remainder) j)

def ports (h : Nat) : Nat → Cmd
  | 0 => atWire h
  | j+1 => cyclic j

def program (e : Expr) := Template.code e.depth e (ports e.depth)

variable {n i u w S : Nat} {e : Expr}

theorem valid (e : Expr) (n k : Nat) : (layers e n).Valid k := by
  apply Template.layout_valid (Nat.le_refl _)
  intro t i hi j
  cases j with
  | zero => simp only [port]; omega
  | succ j =>
    have h := Nat.mod_lt (t*n+i+j) (Nat.zero_lt_of_lt hi)
    exact Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)

theorem wire_sends (hu : u < 2^w) (hs : w + slots e.depth ≤ S) :
    Sends n w S (atWire e.depth) u ((layers e n).wire n id u) := by
  have h := slots_pos e.depth
  intro q
  apply Param.Rel.lt.branch_word _ hu
  rw [parameter_value, Param.Rel.eval]
  change Exec _ _ _ _ _ ⟨_, word w (if u < n then u else root (n+(u-n)*slots e.depth) e.depth), []⟩
  by_cases small : u < n
  · simp only [small, decide_true, ite_true]
    exact .skip (by simp [Store.cost]; omega)
  simp only [small, decide_false, Bool.false_eq_true, ite_false, root]
  have head := Param.exec_sub (p := parameter n) (d := parameter n) (q := q) w u
    (by rw [parameter_value]; omega)
  rw [parameter_value] at head
  exact .seq (head.mono (by omega)) (Template.localAddr_sends h hs _ q)

private theorem mod_sends (hi : i < 2^w) (hs : w ≤ S) :
    Sends n w S Param.remainder i (i%n) := by
  intro q
  have h := Param.exec_remainder (p := parameter n) (q := q) hi
  rw [parameter_value] at h
  exact h.mono hs

theorem cyclic_sends (hn : 0 < n) (hw : n < 2^w) (hu : u < 2^w) (hs : w ≤ S) (j : Nat) :
    Sends n w S (cyclic j) u ((u+j)%n) := by
  intro q
  refine .seq (mod_sends (n := n) hu hs q) ?_
  apply Unary.exec_copies (fun t => ⟨parameter n, word w ((u+t)%n), []⟩) (by simpa [Store.cost])
  intro t
  have endStep := mod_sends (n := n) (i := (u+t)%n + 1) (w := w)
    (by have := Nat.mod_lt (u+t) hn; omega) hs q
  rw [Nat.mod_add_mod, Nat.add_assoc] at endStep
  exact .seq ((Unary.exec_inc w _).mono hs) endStep

theorem realizes (hw : (family e n).size ≤ 2^w) (hs : w + slots e.depth ≤ S) :
    (program e).compile.Realizes (parameter n) (family e n) w S := by
  apply Template.realizes (valid e n (sizeBits n)) hw hs
  intro u hu j
  have hn : 0 < n := by
    cases n with
    | zero => simp at hu
    | succ n => exact Nat.succ_pos _
  have pos := slots_pos e.depth
  change n + sizeBits n * (n * slots e.depth) ≤ 2^w at hw
  rw [← Nat.mul_assoc] at hw
  have := Nat.le_mul_of_pos_right (sizeBits n * n) pos
  cases j with
  | zero => exact wire_sends (by omega) hs
  | succ j =>
    have h : (u+j)%n < (layers e n).inputs := Nat.mod_lt _ hn
    change Sends n w S (cyclic j) u ((layers e n).wire n id ((u+j)%n))
    rw [Layers.wire, ite_eq_left h]
    exact cyclic_sends hn (by omega) (by omega) (by omega) j

theorem uniform_of_size {k : Nat} (hk : ∀ n, (family e n).size ≤ (n+2)^k) :
    LogUniform (program e).compile (family e) k (k + slots e.depth) where
  gates := hk
  inputs n := Nat.le_trans (Nat.le_add_right _ _) (hk n)
  generate n := by
    have pos : 0 < sizeBits n := Nat.succ_pos _
    exact realizes (Nat.le_trans (hk n) (polynomial_fit n k))
      (by rw [Nat.add_mul]; exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ pos) _)

/-- A single generator for every size, not one for each layer count. -/
theorem uniform (e : Expr) :
    ∃ k, LogUniform (program e).compile (family e) k (k + slots e.depth) := by
  have stages : Poly sizeBits := (Poly.param.add (Poly.const 2)).bits.poly
  have h : Poly (fun n => (family e n).size) :=
    Poly.param.add (stages.mul (Poly.param.mul (Poly.const (slots e.depth))))
  obtain ⟨k, hk⟩ := h
  exact ⟨k, uniform_of_size hk⟩

def root (e : Expr) : Gen := (Prog.pre (atWire e.depth) (.ret .inp)).compile

theorem count_le (e : Expr) (n : Nat) :
    (layers e n).count (sizeBits n) ≤ (family e n).size := by
  change n + sizeBits n * n ≤ n + sizeBits n * (n * slots e.depth)
  rw [← Nat.mul_assoc]
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (slots_pos _)) _

/-- The same two machines handle input positions and all intermediate or
    final logical registers. The physical root is computed by `atWire`. -/
theorem evaluate (e : Expr) :
    ∃ k, ∀ n x i, i < (layers e n).count (sizeBits n) →
      let L := layers e n
      let w := k * sizeBits n
      let b := w + (k + slots e.depth) * sizeBits n + 4*(sizeBits n * (e.depth+1))
      let s := Boot.start (root e) (program e).compile (parameter n) (word w i)
      ∃ t, Run.iter (Boot.next (parameter n) x) s t =
          some (.eval (final (program e).compile (word w (L.wire n id i))
            (L.run (inputEnv x) (sizeBits n) i))) ∧
        Run.peak (Boot.next (parameter n) x) Boot.live s t ≤ b ∧
        Boot.workspace (parameter n) x s t ≤ 9*b+16 := by
  obtain ⟨k, hk⟩ := uniform e
  refine ⟨k, ?_⟩
  intro n x i hi L w b s
  have hw := (hk.implements n).gates
  have fit : i < 2^w := Nat.lt_of_lt_of_le hi (Nat.le_trans (count_le e n) hw)
  have h : w + slots e.depth ≤ (k + slots e.depth) * sizeBits n := by
    rw [Nat.add_mul]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) _
  have addr := wire_sends (e := e) (n := n) fit h none
  have rout : Run (root e).step (root e).cost ((k + slots e.depth)*sizeBits n)
      ((root e).start (parameter n) none (word w i))
      ((root e).stop .inp (word w (L.wire n id i))) :=
    Done.compile (a := .pre (atWire e.depth) (.ret .inp)) (.pre addr (.ret addr.end_le))
  obtain ⟨lt, he, hd⟩ := L.correct (valid e n _) x hi
  change (family e n).depth (L.wire n id i) ≤ sizeBits n * (e.depth+1) at hd
  unfold s b
  rw [← he]
  exact Boot.evaluate rout (hk.implements n) x lt (by omega) (by omega)

#print axioms wire_sends
#print axioms cyclic_sends
#print axioms realizes
#print axioms uniform
#print axioms evaluate

end CCV.Generator.Stencil
