import CCV.MixedInput.Segments
import CCV.Congruence.Solve

namespace CCV.MixedInput
open Model Encoding.Extra.Mixed

variable {m n N a : Nat} {b : Data m n N} {ds : Rows n N}

/- The following definitions are the numerical consumer of the output
   buses. They do not contribute any uncharged Boolean gates to `circuit`. -/
def stages (b : Data m n N) := 4096 * Capacity.blocks (feeAt n (output b) n)
def bits (b : Data m n N) := 8 * (stages b + Series.rounds (17*n*N + N + stages b + 8) + 4)
def degree (b : Data m n N) := 2^(Series.rounds (bits b)) - 1
def grid (b : Data m n N) := 2^(bits b)

theorem parameters (h : Reads b ds) :
    let gs := List.ofFn ds
    stages b = Congruence.Params.stages gs ∧ bits b = Congruence.Params.bits gs ∧
    degree b = Congruence.Params.degree gs ∧ grid b = Congruence.Params.grid gs := by
  simp only [stages, bits, degree, grid, (totals h).1, Congruence.Params.stages,
    Congruence.Params.bits, Congruence.Params.degree, Congruence.Params.grid,
    Congruence.Params.ell, Congruence.Params.coords, List.length_ofFn, and_self]

variable (hn : 3 ≤ a+1) {u : Data m n (a+1)} {d : Rows n (a+1)}

/-- An independent table per record. `Boot.table` concatenates these tables;
    `boot_at` locates every entry with a computed prefix word. -/
def boot (u : Data m n (a+1)) := Congruence.Boot.table hn (List.ofFn (records u))

theorem boot_at (u : Data m n (a+1)) (ha : ok u = true) (i : Fin n) {j : Nat}
    (hj : j < (chunk u i).length) :
    (boot hn u)[startAt n (output u) i + j]? = (Congruence.Boot.chunk hn (records u i))[j]? := by
  let gs := List.ofFn (records u)
  let f := Congruence.Boot.chunk hn
  have he : gs = gs.take i.val ++ records u i :: gs.drop (i.val+1) := by
    have eq := List.take_append_drop (i.val+1) gs
    simp [gs, List.take_add_one] at eq
    exact eq.symm
  have ht : boot hn u = (gs.take i.val).flatMap f ++ (f (records u i) ++ (gs.drop (i.val+1)).flatMap f) := by
    change gs.flatMap f = _
    exact (congrArg (List.flatMap f) he).trans (by rw [List.flatMap_append, List.flatMap_cons])
  have hl : ((gs.take i.val).flatMap f).length = startAt n (output u) i := by
    rw [startAt_eq (accepted ha).1 (Nat.le_of_lt i.isLt), Lift.Mixed.row_count]
    exact Congruence.Boot.table_length hn _
  have hb : j < (f (records u i)).length := by
    rw [chunk, Local.length, Lift.Mixed.size_eq] at hj
    rw [show f = Congruence.Boot.chunk hn from rfl, Congruence.Boot.chunk_length]
    exact hj
  rw [ht, List.getElem?_append_right (by omega), hl, Nat.add_sub_cancel_left,
    List.getElem?_append_left hb]

def initial (u : Data m n (a+1)) (i : Nat) : Spin.Coordinates.Data a :=
  let v := ((boot hn u)[i]?.join).getD (Spin.Coordinates.encode (Spin.scalar 0))
  Spin.Coordinates.encode (Spin.Grid.rounded (grid u) (Spin.Coordinates.decode v))

def values (u : Data m n (a+1)) : Nat → Nat → Spin.Coordinates.Data a
  | 0 => initial hn u
  | j+1 => Slots.Mix.advance hn (Slots.Mix.scale j) (assembled u)
      (values u j) (degree u) (grid u)

theorem values_eq (h : Reads u d) (hw : WellTyped (List.ofFn d)) (j : Nat) :
    values hn u j = Congruence.state hn u.input (List.ofFn d) j := by
  obtain ⟨_, _, hd, hg⟩ := parameters h
  induction j with
  | zero =>
    funext i
    rw [values, initial, boot, records_eq h, hg]
    rfl
  | succ k ih => rw [values, assembled_eq h hw, ih, hd, hg, Congruence.state]

def observation (u : Data m n (a+1)) (i : Nat) : Option (Spin.Mat (a+1)) :=
  if i < startAt n (output u) n then
    some (Spin.Coordinates.decode (values hn u (stages u) i)) else none

def recover (u : Data m n (a+1)) (p : Nat) : Option (Val (a+1)) := do
  let k ← readKind n (output u) p
  let i ← readPort n (output u) p
  let y ← observation hn u i
  return Lift.Mixed.decode (Spin.model hn) k y

theorem recover_eq (h : Reads u d) (hw : WellTyped (List.ofFn d)) :
    recover hn u = Congruence.recoverAll hn u.input (List.ofFn d) := by
  funext p
  rw [recover, readKind_eq h hw, readPort_eq h hw]
  unfold observation
  rw [(totals h).2, values_eq hn h hw, (parameters h).1]
  rfl

def interpret (u : Data m n (a+1)) : Option (Nat → Option (Val (a+1))) :=
  if ok u then some (recover hn u) else none

/-- `Reads` here only identifies individual input records. It does not imply
    acyclicity, successful type checking, or existence of any port. -/
theorem interpret_solve (h : Reads u d) :
    interpret hn u = Congruence.solve hn u.input (List.ofFn d) := by
  rw [interpret, flag_reads h hn, Congruence.solve]
  cases he : check (List.ofFn d) with
  | none => rfl
  | some z =>
    rw [recover_eq hn h ((check_some_iff _ _).mp he).1]
    rfl

theorem interpret_eq (u : Data m n (a+1)) :
    interpret hn u = (execute u).map Store.out := by
  cases ha : ok u with
  | false => rw [interpret, ha, (flag_reject u).mp ha]; rfl
  | true =>
    obtain ⟨d, hd⟩ := (flag_iff u).mp ha
    rw [interpret_solve hn (decode_iff.mp hd).1, Congruence.solve_eq, execute, hd, Option.bind_some]

theorem interpret_encode (x : Fin m → Bool) (hc : Covered m d) :
    interpret hn (encode x d hc) = (run (Encoding.Extra.extend x) (List.ofFn d)).map Store.out := by
  rw [interpret_eq, execute_encode x hc hn]

#print axioms parameters
#print axioms boot_at
#print axioms values_eq
#print axioms recover_eq
#print axioms interpret_solve
#print axioms interpret_eq
#print axioms interpret_encode

end CCV.MixedInput
