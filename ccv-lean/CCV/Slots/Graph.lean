import CCV.Slots.Row

namespace CCV.Slots.Mix

open CCV.Ball CCV.Spin CCV.Lift
open CCV.Lift.Mixed hiding decode
open CCV.Spin.Coordinates (Data decode)

variable {m n L : Nat} {r : Rat} {α : Type}

/-- Rows use absolute indices. Truncating the callback to strictly earlier
    rows makes the evaluator total even before a topology proof is supplied. -/
def sweep (rs : List (Node n)) (d : α) (f : Nat → Node n → (Nat → α) → α) (i : Nat) : α :=
  if h : i < rs.length then
    f i rs[i] (fun j => if hji : j < i then sweep rs d f j else d)
  else d
termination_by i

theorem sweep_eq {rs : List (Node n)} (ht : Topo rs) (d : α)
    (f : Nat → Node n → (Nat → α) → α) {i : Nat} {q : Node n} (hq : rs[i]? = some q)
    (hf : ∀ u v, (∀ j ∈ q.refs, u j = v j) → f i q u = f i q v) :
    sweep rs d f i = f i q (sweep rs d f) := by
  obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp hq
  rw [sweep, dite_eq_left hi]
  apply hf; intro j hj
  exact dite_eq_left (ht i _ hq j hj)

theorem point_congr (hn : 3 ≤ n) (r : Rat) (q : Node n) {x z : Nat → Mat n}
    (h : ∀ j ∈ q.refs, x j = z j) : point hn r q x = point hn r q z := by
  apply Option.some.inj
  rw [← point_eval, ← point_eval]
  exact q.eval_congr _ (fun i hi => congrArg some (h i hi))

theorem raw_congr (hn : 3 ≤ m+1) (r : Rat) (q : Node (m+1)) {a b : Nat → Table L m}
    (h : ∀ j ∈ q.refs, a j = b j) : raw hn r q a = raw hn r q b := by
  cases q with
  | src o => cases o <;> rfl
  | un o i => cases o <;> rw [raw, raw, h i (by simp [Row.refs])]
  | bin o i j => rw [raw, raw, h i (by simp [Row.refs]), h j (by simp [Row.refs])]

def exactAt (hn : 3 ≤ n) (r : Rat) (rs : List (Node n)) : Nat → Mat n :=
  sweep rs (scalar 0) (fun _ q => point hn r q)

theorem exact_eq (hn : 3 ≤ n) (r : Rat) {rs : List (Node n)} (ht : Topo rs) {i : Nat}
    {q : Node n} (hq : rs[i]? = some q) : exactAt hn r rs i = point hn r q (exactAt hn r rs) :=
  sweep_eq ht _ _ hq (fun _ _ => point_congr hn r q)

theorem read_exact (hn : 3 ≤ n) (r : Rat) {rs : List (Node n)} (ht : Topo rs)
    {i : Nat} (hi : i < rs.length) :
    read (alg (model hn) (scalar r)) rs i = some (exactAt hn r rs i) := by
  symm
  apply read_unique _ ht (fun j => some (exactAt hn r rs j)) _ hi
  intro k q hq
  rw [point_eval, exact_eq hn r ht hq]

variable (hn : 3 ≤ m+1) (r : Rat) (rs : List (Node (m+1))) (y : Nat → Data m)

def oldRow (q : Node (m+1)) := point hn r q (fun i => decode (y i))

def error (i : Nat) (q : Node (m+1)) := sub (decode (y i)) (oldRow hn r y q)

def tables (L : Nat) : Nat → Table L m :=
  sweep rs (fun _ => Coordinates.encode (scalar 0)) (fun i q a => (raw hn r q a).freeze (y i))

/-- The exact frozen endpoint uses pointwise matrix operations, never a series
    evaluation or a call to `tables`. -/
def ends : Nat → Mat (m+1) :=
  sweep rs (scalar 0) (fun i q s => add (point hn (r*(9/8)) q s) (error hn r y i q))

def advance (L g : Nat) : Nat → Data m := fun i => (tables hn r rs y L i).next g

variable {rs} {i : Nat} {q : Node (m+1)}

theorem tables_eq (L : Nat) (ht : Topo rs) (hq : rs[i]? = some q) :
    tables hn r rs y L i = (raw hn r q (tables hn r rs y L)).freeze (y i) := by
  unfold tables
  apply sweep_eq ht _ _ hq
  intro a b h; rw [raw_congr hn r q h]

theorem ends_eq (ht : Topo rs) (hq : rs[i]? = some q) :
    ends hn r rs y i = add (point hn (r*(9/8)) q (ends hn r rs y)) (error hn r y i q) := by
  unfold ends
  apply sweep_eq ht _ _ hq
  intro a b h; rw [point_congr hn _ q h]

theorem saved (L : Nat) (ht : Topo rs) (hi : i < rs.length) :
    (tables hn r rs y L i).coeff 0 = decode (y i) := by
  rw [tables_eq hn r y L ht (List.getElem?_eq_getElem hi), Table.freeze_zero]

theorem old_eq (L : Nat) (ht : Topo rs) (hq : rs[i]? = some q) :
    (raw hn r q (tables hn r rs y L)).coeff 0 = oldRow hn r y q := by
  rw [raw_zero]; apply point_congr; intro k hk
  exact saved hn r y L ht (Nat.lt_trans (ht i q hq k hk) (List.getElem?_eq_some_iff.mp hq).1)

theorem error_eq (L : Nat) (ht : Topo rs) (hq : rs[i]? = some q) :
    (raw hn r q (tables hn r rs y L)).defect (y i) = error hn r y i q := by
  rw [Table.defect, old_eq hn r y L ht hq]; rfl

#print axioms read_exact
#print axioms tables_eq
#print axioms ends_eq
#print axioms saved
#print axioms old_eq
#print axioms error_eq

end CCV.Slots.Mix
