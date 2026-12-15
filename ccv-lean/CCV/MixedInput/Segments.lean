import CCV.MixedInput.Operands

namespace CCV.MixedInput
open Model Sharing Encoding.Extra.Mixed

namespace Local
open Lift
variable {l : Lang} {a z : Nat → Option Nat}

/-- Postorder for a single expression at an absolute base. The generated rows
    and result require no access to the preceding list of arithmetic rows. -/
def fragment (z : Nat → Option Nat) : Expr l → Nat → List (Row l) × Nat
  | .port p, _ => ([], (z p).getD 0)
  | .src op, k => ([.src op], k)
  | .un op e, k =>
    let u := fragment z e k
    (u.1 ++ [.un op u.2], k + e.size)
  | .bin op e f, k =>
    let u := fragment z e k
    let v := fragment z f (k + e.size)
    (u.1 ++ v.1 ++ [.bin op u.2 v.2], k + e.size + f.size)

theorem fragment_eq (e : Expr l) (rs : List (Row l)) (agree : ∀ p ∈ e.refs, a p = z p) :
    e.flatten a rs = (rs ++ (fragment z e rs.length).1, (fragment z e rs.length).2) := by
  induction e generalizing rs with
  | port p => simp [Expr.flatten, fragment, agree p (by simp [Expr.refs])]
  | src op => rfl
  | un op e ih =>
    simp only [Expr.flatten, fragment, Expr.flatten_length]
    rw [ih rs agree, List.append_assoc]
  | bin op e f ihe ihf =>
    have ha : ∀ p ∈ e.refs, a p = z p := fun p h => agree p (List.mem_append.mpr (.inl h))
    have hb : ∀ p ∈ f.refs, a p = z p := fun p h => agree p (List.mem_append.mpr (.inr h))
    simp only [Expr.flatten, fragment, Expr.flatten_length]
    rw [ihf _ hb, Expr.flatten_length, ihe _ ha]
    simp only [List.append_assoc]

def one (z : Nat → Option Nat) (e : Option (Expr l)) (k : Nat) : List (Row l) :=
  e.elim [] fun u => (fragment z u k).1

theorem one_eq (e : Option (Expr l)) (rs : List (Row l))
    (agree : ∀ p ∈ e.elim [] Expr.refs, a p = z p) :
    (appendOne e a rs).1 = rs ++ one z e rs.length := by
  cases e with
  | none => simp [appendOne, one]
  | some e => exact congrArg Prod.fst (fragment_eq e rs agree)

def block (z : Nat → Option Nat) (b : Block l) (k : Nat) :=
  one z b.1 k ++ one z b.2 (k + b.1.elim 0 Expr.size)

theorem block_eq (b : Block l) (rs : List (Row l)) (agree : ∀ p ∈ b.refs, a p = z p) :
    (b.flatten a rs).1 = rs ++ block z b rs.length := by
  have ha : ∀ p ∈ b.1.elim [] Expr.refs, a p = z p := fun p h => agree p (List.mem_append.mpr (.inl h))
  have hb : ∀ p ∈ b.2.elim [] Expr.refs, a p = z p := fun p h => agree p (List.mem_append.mpr (.inr h))
  change (appendOne b.2 a (appendOne b.1 a rs).1).1 = _
  rw [one_eq _ _ hb, appendOne_length, one_eq _ _ ha, List.append_assoc, block]

theorem length (z : Nat → Option Nat) (b : Block l) (k : Nat) : (block z b k).length = b.size := by
  have aux (e : Expr l) (j : Nat) : (fragment z e j).1.length = e.size := by
    induction e generalizing j <;> simp [fragment, Expr.size, *, Nat.add_assoc]
  rcases b with ⟨_ | e, _ | f⟩ <;> simp [block, one, Block.size, aux]

end Local

variable {m n N : Nat} {b : Data m n N} {ds : Rows n N}

/-- Each block uses its own record and its own fixed lanes (base, source
    and two parent addresses). There is no dynamic port-table lookup. -/
def chunk (b : Data m n N) (i : Fin n) :=
  Local.block (localPort n (output b) i (records b i))
    (Lift.Mixed.emit (fun _ => loadAt n (output b) i) (records b i)) (startAt n (output b) i)

def assembled (b : Data m n N) := (List.ofFn (chunk b)).flatten

theorem chunk_bound (b : Data m n N) (i : Fin n) : (chunk b i).length ≤ 17 := by
  rw [chunk, Local.length]
  exact Lift.Mixed.size_le _ _

theorem chunk_step (h : Reads b ds) (hw : WellTyped (List.ofFn ds)) (i : Fin n) :
    (Lift.Mixed.net b.input ((List.ofFn ds).take (i.val+1))).rows =
      (Lift.Mixed.net b.input ((List.ofFn ds).take i.val)).rows ++ chunk b i := by
  let gs := List.ofFn ds
  have hl := ((wellTyped_rows ds).mp hw).2.1
  have he : gs.take (i.val+1) = gs.take i.val ++ [ds i] := by simp [gs, List.take_add_one]
  have hp := (Lift.compile_prefix Gate.refs (Lift.Mixed.emit b.input) (gs.take i.val) (gs.drop i.val)).2
  rw [List.take_append_drop, List.length_take,
    Nat.min_eq_left (by simp [gs] : i.val ≤ gs.length)] at hp
  rw [he, chunk, records_eq h, startAt_eq h (Nat.le_of_lt i.isLt), emit_eq h i,
    Lift.Mixed.net, Lift.compile_snoc]
  apply Local.block_eq
  intro p hmem
  have href := Lift.Mixed.«scoped» N b.input (ds i) p hmem
  exact (hp p ((hl i).1.2 p href)).symm.trans (localPort_eq h hw i href).symm

theorem chunks_take (h : Reads b ds) (hw : WellTyped (List.ofFn ds)) (k : Nat) (hk : k ≤ n) :
    ((List.ofFn (chunk b)).take k).flatten = (Lift.Mixed.net b.input ((List.ofFn ds).take k)).rows := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have he : (List.ofFn (chunk b)).take (k+1) =
        (List.ofFn (chunk b)).take k ++ [chunk b ⟨k,hk⟩] := by
      simp [List.take_add_one, show k < n from hk]
    rw [he, List.flatten_append, ih (by omega), chunk_step h hw ⟨k,hk⟩]
    simp

theorem assembled_eq (h : Reads b ds) (hw : WellTyped (List.ofFn ds)) :
    assembled b = (Lift.Mixed.net b.input (List.ofFn ds)).rows := by
  have e := chunks_take h hw n (Nat.le_refl _)
  rw [List.take_of_length_le (Nat.le_of_eq List.length_ofFn),
    List.take_of_length_le (Nat.le_of_eq List.length_ofFn)] at e
  exact e

theorem chunk_at (ha : ok b = true) (i : Fin n) {d : Nat} (hd : d < (chunk b i).length) :
    (assembled b)[startAt n (output b) i + d]? = (chunk b i)[d]? := by
  obtain ⟨h, _, hw⟩ := accepted ha
  let xs := List.ofFn (chunk b)
  have eq : xs = xs.take i.val ++ chunk b i :: xs.drop (i.val+1) := by
    have he := List.take_append_drop (i.val+1) xs
    simp [xs, List.take_add_one] at he
    exact he.symm
  have len : (xs.take i.val).flatten.length = startAt n (output b) i := by
    rw [startAt_eq h (Nat.le_of_lt i.isLt)]
    exact congrArg List.length (chunks_take h hw _ (Nat.le_of_lt i.isLt))
  change xs.flatten[_]? = _
  rw [eq, List.flatten_append, List.flatten_cons, List.getElem?_append_right (by omega),
    len, Nat.add_sub_cancel_left, List.getElem?_append_left hd]

#print axioms Local.block_eq
#print axioms chunk_bound
#print axioms chunk_step
#print axioms assembled_eq
#print axioms chunk_at

end CCV.MixedInput
