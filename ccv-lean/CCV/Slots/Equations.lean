import CCV.Slots.Quadratic
import CCV.Slots.Stage

namespace CCV.Slots.Mix

open CCV.Ball CCV.Spin CCV.Lift
open CCV.Spin.Coordinates (Data decode)

variable {m L g : Nat} {D e r : Rat} {hn : 3 ≤ m+1}
    {rs : List (Node (m+1))} {y : Nat → Data m} {a b : Nat → Table L m}

/-- Coefficient of degree k+1. The inverse case contains a bilinear term in
    the parent and output coefficients, with a fixed linear solve at order zero.
    Neither the determinant series nor the slotted action occurs here. -/
def rhs (hn : 3 ≤ m+1) (r : Rat) (q : Node (m+1)) (a : Nat → Table L m)
    (u : Table L m) (k : Nat) : Mat (m+1) :=
  match q with
  | .src .high => scalar (if k = 0 then r else 0)
  | .src .low => scalar (r⁻¹ * (-1)^(k+1))
  | .un .inv i => Table.rhs (a i) u k
  | .un (.lin o) i => un hn o ((a i).coeff (k+1)) ((a i).coeff (k+1))
  | .bin o i j => bin hn o ((a i).coeff (k+1)) ((a j).coeff (k+1))

def Equations (hn : 3 ≤ m+1) (r : Rat) (rs : List (Node (m+1))) (y : Nat → Data m)
    (a : Nat → Table L m) : Prop := ∀ (i : Nat) q, rs[i]? = some q →
  (a i).coeff 0 = decode (y i) ∧ ∀ k, k < L → (a i).coeff (k+1) = rhs hn r q a (a i) k

theorem Stage.equations (H : Stage hn r rs y L g D e) : Equations hn r rs y (tables hn r rs y L) := by
  intro i q hq
  rw [tables_eq hn r y L H.topo hq]
  let t := tables hn r rs y L
  refine ⟨Table.freeze_zero .., ?_⟩
  intro k hk
  cases q with
  | src o =>
    rw [Table.freeze_pos _ _ _ (Nat.succ_pos _)]
    cases o
    · rw [raw, Table.coeff_pack hk (centered_scalar _), posCoeff, rhs]
      congr 1; split <;> split <;> first | rfl | omega
    · rw [raw, Table.coeff_pack hk (centered_scalar _)]; rfl
  | un o j =>
    cases o with
    | inv =>
      have hj := Nat.lt_trans (H.topo i _ hq j (by simp [Row.refs])) (List.getElem?_eq_some_iff.mp hq).1
      have pd := ((H.common hj).definite H.budget.pos H.budget.err H.budget.depth (H.spectra j hj).1).1
      exact (Table.frozen_equation H.budget.dim (t j) (y i)
        (Rat.ne_of_gt ((rep hn).a_pos pd)) (Rat.ne_of_gt ((rep hn).det_pos pd))).2 k hk
    | lin o =>
      rw [Table.freeze_pos _ _ _ (Nat.succ_pos _)]
      exact Table.coeff_pack hk (centered_un hn o (t j) _ hk)
  | bin o j l =>
    rw [Table.freeze_pos _ _ _ (Nat.succ_pos _)]
    exact Table.coeff_pack hk (centered_bin hn o (t j) (t l) _ hk)

private theorem rhs_ext {q : Node (m+1)} (hn : 3 ≤ m+1) (r : Rat) {u v : Table L m}
    (hp : ∀ j ∈ q.refs, a j = b j) {k : Nat} (hl : ∀ i, i ≤ k → u.coeff i = v.coeff i) :
    rhs hn r q a u k = rhs hn r q b v k := by
  cases q with
  | src o => cases o <;> rfl
  | un o j =>
    have he := hp j (by simp [Row.refs])
    cases o with
    | lin o => rw [rhs, rhs, he]
    | inv =>
      rw [rhs, rhs, he, Table.rhs, Table.rhs]
      apply congrArg (linv _); apply congrArg (scl _)
      apply Recip.matSum_eq; intro i hi; rw [hl i hi]
  | bin o i j => rw [rhs, rhs, hp i (by simp [Row.refs]), hp j (by simp [Row.refs])]

theorem Equations.unique (ha : Equations hn r rs y a) (hb : Equations hn r rs y b)
    (ht : Topo rs) {i : Nat} (hi : i < rs.length) : a i = b i := by
  apply ht.row_induction (P := fun j => a j = b j) hi
  intro j q hq ih
  obtain ⟨ha0,ha'⟩ := ha j q hq
  obtain ⟨hb0,hb'⟩ := hb j q hq
  have same (k : Nat) (hk : k ≤ L) : (a j).coeff k = (b j).coeff k := by
    induction k using Nat.strongRecOn with
    | ind k hs =>
      cases k with
      | zero => exact ha0.trans hb0.symm
      | succ k =>
        rw [ha' k hk, hb' k hk]
        exact rhs_ext hn r ih (fun i hi => hs i (by omega) (by omega))
  exact Table.ext_coeff same

theorem Equations.tail (ha : Equations hn r rs y a) (H : Stage hn r rs y L g D e)
    {i : Nat} (hi : i < rs.length) :
    Near (4*D*(1/4)^(L+1)) ((rep hn).op (ends hn r rs y i)) ((rep hn).op (a i).value) := by
  rw [ha.unique H.equations H.topo hi]; exact H.tail hi

theorem Equations.rounded (ha : Equations hn r rs y a) (H : Stage hn r rs y L g D e)
    {i : Nat} (hi : i < rs.length) : Rounded (rep hn) D g ((a i).next g) (ends hn r rs y i) := by
  rw [ha.unique H.equations H.topo hi]; exact H.rounded hi

#print axioms Stage.equations
#print axioms Equations.unique
#print axioms Equations.tail
#print axioms Equations.rounded

end CCV.Slots.Mix
