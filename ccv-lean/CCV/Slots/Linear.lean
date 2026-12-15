import CCV.Slots.LinearLift

namespace CCV.Slots

open CCV.Ball CCV.Spin

variable {n L k : Nat} {V ι : Type} [Space V] (R : Rep n V) {D e : Rat}

section Row

variable (is : List ι) (w : ι → Rat) (c : ι → Congruence V V) (A : ι → Mat n)

/-- The exact row, its coefficient rows through L, and the separate endpoint
    row are specified only on V. The lifted equations follow from these. -/
theorem linear_series (C : ι → Nat → Mat n) (s : ι → Mat n)
    {X z : Mat n} {F : Nat → Mat n} (hw : ∀ i ∈ is, 0 ≤ w i)
    (hx : R.op X = weightedRow (W := fun _ => V) is w c (fun i => R.op (A i)))
    (hf : ∀ j, j ≤ L → R.op (F j) =
      weightedRow (W := fun _ => V) is w c (fun i => R.op (C i j)))
    (hz : R.op z = weightedRow (W := fun _ => V) is w c (fun i => R.op (s i)))
    (parents : ∀ i ∈ is, Chain .series D e k (Box.diag (L := L) (R.op (A i)))
      (Box.lift R (C i) (s i))) :
    Chain .series D e k (Box.diag (L := L) (R.op X)) (Box.lift R F z) := by
  rw [hx, ← diag_weightedRow, ← lift_weightedRow is w c R C s hf hz]
  exact Chain.linear (W := fun _ => Box L V) (fun i => boxCongruence L (c i)) hw parents

theorem linear_center (Y : ι → Mat n) {X T : Mat n} (hw : ∀ i ∈ is, 0 ≤ w i)
    (hx : R.op X = weightedRow (W := fun _ => V) is w c (fun i => R.op (A i)))
    (ht : R.op T = weightedRow (W := fun _ => V) is w c (fun i => R.op (Y i)))
    (parents : ∀ i ∈ is, Chain .center D e k (R.op (A i)) (R.op (Y i))) :
    Chain .center D e k (R.op X) (R.op T) := by
  rw [hx, ht]
  exact Chain.linear (W := fun _ => V) c hw parents

end Row

/-- Neither a projection property nor invertibility of S is required. -/
def compressCongruence (S : Mat n) : Congruence V V where
  map := R.op S
  adj := R.op S
  map_add := R.op_addV S
  map_sub := R.op_subV S
  pairing := R.op_sa S

theorem op_compress_row (S A : Mat n) :
    R.op (compress S A) = weightedRow (W := fun _ => V) [()] (fun _ => 1)
      (fun _ => compressCongruence R S) (fun _ => R.op A) := by
  funext u
  apply R.ext; intro t
  rw [R.op_compress, R.op_sa S, ip_weightedRow_cons, ip_weightedRow_nil,
    Rat.one_mul, Rat.add_zero]
  rfl

theorem op_add_row (A B : Mat n) :
    R.op (add A B) = weightedRow (W := fun _ => V) [true, false] (fun _ => 1)
      (fun _ => compressCongruence R (scalar 1)) (fun i => R.op (if i then A else B)) := by
  funext u
  apply R.ext; intro t
  simp only [R.op_add, ip_add_right, ip_weightedRow_cons, ip_weightedRow_nil,
    Rat.one_mul, Rat.add_zero, compressCongruence, R.op_one]
  rfl

variable {A B Y Z s z : Mat n} {C F : Nat → Mat n}

theorem add_series
    (ha : Chain .series D e k (Box.diag (L := L) (R.op A)) (Box.lift R C s))
    (hb : Chain .series D e k (Box.diag (L := L) (R.op B)) (Box.lift R F z)) :
    Chain .series D e k (Box.diag (L := L) (R.op (add A B)))
      (Box.lift R (fun j => add (C j) (F j)) (add s z)) := by
  apply linear_series R [true, false] (fun _ => 1) (fun _ => compressCongruence R (scalar 1))
    (fun i => if i then A else B) (fun i j => if i then C j else F j)
    (fun i => if i then s else z) (fun _ _ => by decide) (op_add_row R A B)
    (fun j _ => op_add_row R (C j) (F j)) (op_add_row R s z)
  intro i _
  cases i
  · exact hb
  · exact ha

theorem add_center (ha : Chain .center D e k (R.op A) (R.op Y))
    (hb : Chain .center D e k (R.op B) (R.op Z)) :
    Chain .center D e k (R.op (add A B)) (R.op (add Y Z)) := by
  apply linear_center R [true, false] (fun _ => 1) (fun _ => compressCongruence R (scalar 1))
    (fun i => if i then A else B) (fun i => if i then Y else Z)
    (fun _ _ => by decide) (op_add_row R A B) (op_add_row R Y Z)
  intro i _
  cases i
  · exact hb
  · exact ha

theorem compress_series (S : Mat n)
    (h : Chain .series D e k (Box.diag (L := L) (R.op A)) (Box.lift R C s)) :
    Chain .series D e k (Box.diag (L := L) (R.op (compress S A)))
      (Box.lift R (fun j => compress S (C j)) (compress S s)) :=
  linear_series R [()] (fun _ => 1) (fun _ => compressCongruence R S)
    (fun _ => A) (fun _ => C) (fun _ => s) (fun _ _ => by decide)
    (op_compress_row R S A) (fun j _ => op_compress_row R S (C j)) (op_compress_row R S s)
    (fun _ _ => h)

theorem compress_center (S : Mat n) (h : Chain .center D e k (R.op A) (R.op Y)) :
    Chain .center D e k (R.op (compress S A)) (R.op (compress S Y)) :=
  linear_center R [()] (fun _ => 1) (fun _ => compressCongruence R S)
    (fun _ => A) (fun _ => Y) (fun _ _ => by decide) (op_compress_row R S A)
    (op_compress_row R S Y) (fun _ _ => h)

#print axioms linear_series
#print axioms linear_center
#print axioms op_compress_row
#print axioms op_add_row
#print axioms add_series
#print axioms add_center
#print axioms compress_series
#print axioms compress_center

end CCV.Slots
