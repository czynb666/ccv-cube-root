import CCV.Slots.Core

namespace CCV.Slots

open CCV.Ball CCV.Spin

variable {V ι : Type} [Space V] {L n : Nat}

/-- The same test map and its adjoint on all ordinary cells and the extra cell. -/
def boxCongruence (L : Nat) (c : Congruence V V) : Congruence (Box L V) (Box L V) where
  map := Box.diag c.map
  adj := Box.diag c.adj
  map_add u v := by
    change Box.diag c.map (Box.zip addV u v) = Box.zip addV (Box.diag c.map u) (Box.diag c.map v)
    simp only [Box.diag, Box.zip, c.map_add]
  map_sub u v := by
    change Box.diag c.map (Box.zip subV u v) = Box.zip subV (Box.diag c.map u) (Box.diag c.map v)
    simp only [Box.diag, Box.zip, c.map_sub]
  pairing t u := by
    change Box.pair t (Box.diag c.adj u) = Box.pair (Box.diag c.map t) u
    simp only [Box.pair, Box.read_diag, Box.extra_diag, c.pairing]

private theorem row_cons (i : ι) (is : List ι) (w : ι → Rat) (c : ι → Congruence V V)
    (A : ι → V → V) (u : V) :
    weightedRow (W := fun _ => V) (i :: is) w c A u =
      addV (smulV (w i) ((c i).adj (A i ((c i).map u))))
        (weightedRow (W := fun _ => V) is w c A u) := rfl

variable (is : List ι) (w : ι → Rat) (c : ι → Congruence V V)

theorem diag_weightedRow (L : Nat) (A : ι → V → V) :
    weightedRow (W := fun _ => Box L V) is w (fun i => boxCongruence L (c i))
        (fun i => Box.diag (A i)) =
      Box.diag (weightedRow (W := fun _ => V) is w c A) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    funext u
    rw [row_cons, ih]
    rfl

variable (R : Rep n V)

include R in
/-- Adjointness suffices: no extra scalar-linearity axiom on the test map. -/
theorem project_congruence (a : Congruence V V) (u : Box L V) :
    Box.project (Box.diag a.map u) = a.map (Box.project u) := by
  apply R.ext; intro t
  have h (v : V) : ip t (a.map v) = ip (a.adj t) v := by
    rw [ip_symm t, ← a.pairing, ip_symm v]
  simp only [h, Box.project_ip, Box.read_diag, Box.extra_diag]

private theorem proj_row_step (m : Nat) (r : Rat) (f g : Nat → Rat) :
    ordinaryProj m (fun j => r * f j + g j) = r * ordinaryProj m f + ordinaryProj m g := by
  induction m with
  | zero => simp only [ordinaryProj, Rat.mul_zero, Rat.zero_add]
  | succ m ih => simp only [ordinaryProj, ih]; grind

private theorem project_row_step (r : Rat) (a : Congruence V V) (t : V) (x y : Box L V) :
    ip t (Box.project (addV (smulV r (Box.diag a.adj x)) y)) =
      r * ip (a.map t) (Box.project x) + ip t (Box.project y) := by
  change ip t (Box.project (Box.zip addV (Box.diag (smulV r) (Box.diag a.adj x)) y)) = _
  simp only [Box.project_ip, Box.read_zip, Box.read_diag, Box.extra_zip, Box.extra_diag,
    ip_add_right, ip_smul_right, a.pairing, proj_row_step]
  grind

variable (C : ι → Nat → Mat n) (s : ι → Mat n)

theorem project_weightedRow (u : Box L V) :
    Box.project (weightedRow (W := fun _ => Box L V) is w (fun i => boxCongruence L (c i))
        (fun i => Box.lift R (C i) (s i)) u) =
      weightedRow (W := fun _ => V) is w c (fun i => R.op (s i)) (Box.project u) := by
  apply R.ext; intro t
  induction is with
  | nil =>
    change ip t (Box.project (Box.diag (smulV 0) u)) = _
    simp only [Box.project_ip, Box.read_diag, Box.extra_diag, ip_smul_right, Rat.zero_mul,
      Rat.mul_zero, Rat.add_zero, ip_weightedRow_nil]
    exact Box.proj_zero (fun _ _ => rfl)
  | cons i is ih =>
    rw [row_cons, ip_weightedRow_cons]
    change ip t (Box.project (addV (smulV (w i) (Box.diag (c i).adj
      (Box.lift R (C i) (s i) (Box.diag (c i).map u)))) _)) = _
    rw [project_row_step, ih, Box.project_lift, project_congruence R]

private theorem total_row_step (m : Nat) (r : Rat) (f g h : Nat → Rat) :
    total m (fun j => h j * (r * f j + g j)) =
      r * total m (fun j => h j * f j) + total m (fun j => h j * g j) := by
  induction m with
  | zero => simp only [total, Rat.mul_zero, Rat.zero_add]
  | succ m ih => simp only [total, ih]; grind

/-- Interchange the row with the finite convolution, with no restriction on the input. -/
theorem read_weightedRow {k : Nat} (hk : k ≤ L) (t : V) (u : Box L V) :
    ip t (Box.read k (weightedRow (W := fun _ => Box L V) is w
        (fun i => boxCongruence L (c i)) (fun i => Box.lift R (C i) (s i)) u)) =
      total (k+1) (fun j => (1/2 : Rat)^(k-j) * ip t
        (weightedRow (W := fun _ => V) is w c (fun i => R.op (C i (k-j))) (Box.read j u))) := by
  induction is with
  | nil =>
    change ip t (Box.read k (Box.diag (smulV 0) u)) = _
    simp only [Box.read_diag, ip_smul_right, ip_weightedRow_nil, Rat.zero_mul, Rat.mul_zero]
    rw [Box.total_point _ (k+1) _ (fun _ _ _ => rfl), ite_eq_right (Nat.lt_irrefl _)]
  | cons i is ih =>
    rw [row_cons]
    change ip t (Box.read k (Box.zip addV (Box.diag (smulV (w i))
      (Box.diag (c i).adj (Box.lift R (C i) (s i) (Box.diag (c i).map u)))) _)) = _
    rw [Box.read_zip, ip_add_right, ih, Box.read_diag, ip_smul_right, Box.read_diag,
      (c i).pairing, Box.read_lift R _ _ hk, Box.conv, Box.ip_vsum]
    simp only [Box.term, ip_smul_right, Box.read_diag, ip_weightedRow_cons, total_row_step]

/-- Coefficient closure is needed only through L; the endpoint is specified separately. -/
theorem lift_weightedRow {F : Nat → Mat n} {z : Mat n}
    (hf : ∀ j, j ≤ L → R.op (F j) =
      weightedRow (W := fun _ => V) is w c (fun i => R.op (C i j)))
    (hz : R.op z = weightedRow (W := fun _ => V) is w c (fun i => R.op (s i))) :
    weightedRow (W := fun _ => Box L V) is w (fun i => boxCongruence L (c i))
        (fun i => Box.lift R (C i) (s i)) = Box.lift R F z := by
  funext u
  apply Box.ext_project R
  · intro k hk
    apply R.ext; intro t
    rw [read_weightedRow is w c R C s hk, Box.read_lift R F z hk, Box.conv, Box.ip_vsum]
    congr 1
    funext j
    rw [Box.term, ip_smul_right, hf (k-j) (Nat.le_trans (Nat.sub_le k j) hk)]
  · rw [project_weightedRow, Box.project_lift, hz]

#print axioms boxCongruence
#print axioms diag_weightedRow
#print axioms project_congruence
#print axioms project_weightedRow
#print axioms read_weightedRow
#print axioms lift_weightedRow

end CCV.Slots
