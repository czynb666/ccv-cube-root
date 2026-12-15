import CCV.Ball.Base

namespace CCV.Ball

variable {V : Type} [Space V] {l r : Rat} {X Y T : V → V}

def scaleOp (r : Rat) (X : V → V) (u : V) : V := smulV r (X u)

theorem q_scaleOp (r : Rat) (X : V → V) (u : V) :
    q (scaleOp r X) u = r * q X u := ip_smul_right _ _ _

theorem SA.scaleOp (h : SA X) (r : Rat) : SA (scaleOp r X) := by
  intro u v
  unfold CCV.Ball.scaleOp
  rw [ip_smul_right, ip_smul_left, h u v]

theorem PSD.scaleOp (h : PSD X) (hr : 0 ≤ r) : PSD (scaleOp r X) := by
  intro u
  rw [q_scaleOp]
  exact Rat.mul_nonneg hr (h u)

theorem B_scaleOp (l r : Rat) (X T : V → V) (u v : V) :
    B l (scaleOp r X) (scaleOp r T) u v = r * B l X T u v := by
  simp only [B, q_scaleOp, scaleOp, ip_smul_right]
  grind

theorem InBall.scaleOp (h : InBall l X T) (hr : 0 ≤ r) :
    InBall l (scaleOp r X) (scaleOp r T) := by
  intro u v
  rw [B_scaleOp]
  exact Rat.mul_nonneg hr (h u v)

theorem inBall_scaleOp_iff (hr : 0 < r) :
    InBall l (scaleOp r X) (scaleOp r T) ↔ InBall l X T := by
  refine ⟨fun h u v => ?_, fun h => h.scaleOp (Rat.le_of_lt hr)⟩
  apply Rat.le_of_mul_le_mul_left _ hr
  rw [Rat.mul_zero, ← B_scaleOp]
  exact h u v

theorem Sandwich.scaleOp (h : Sandwich l X Y) (hr : 0 ≤ r) :
    Sandwich l (scaleOp r X) (scaleOp r Y) := by
  intro u
  simp only [q_scaleOp]
  have hlo := Rat.mul_le_mul_of_nonneg_left (h u).1 hr
  have hhi := Rat.mul_le_mul_of_nonneg_left (h u).2 hr
  grind

/-- A parent test map and its adjoint. No symmetry of the parent operator is needed. -/
structure Congruence (V W : Type) [Space V] [Space W] where
  map : V → W
  adj : W → V
  map_add (u v : V) : map (addV u v) = addV (map u) (map v)
  map_sub (u v : V) : map (subV u v) = subV (map u) (map v)
  pairing (v : V) (z : W) : ip v (adj z) = ip (map v) z

section Row

variable {ι : Type} {W : ι → Type} [∀ i, Space (W i)]
    {is : List ι} {w : ι → Rat} {A D : (i : ι) → W i → W i}

/-- Terms may have different parent spaces. An index can occur more than once.
    `smulV 0 u` represents zero in every pairing, also for a degenerate space. -/
def weightedRow (is : List ι) (w : ι → Rat) (C : (i : ι) → Congruence V (W i))
    (A : (i : ι) → W i → W i) (u : V) : V :=
  is.foldr (fun i z => addV (smulV (w i) ((C i).adj (A i ((C i).map u)))) z) (smulV 0 u)

variable (C : (i : ι) → Congruence V (W i))

theorem ip_weightedRow_nil (w : ι → Rat) (A : (i : ι) → W i → W i) (u v : V) :
    ip v (weightedRow [] w C A u) = 0 := by
  change ip v (smulV 0 u) = 0
  rw [ip_smul_right, Rat.zero_mul]

theorem ip_weightedRow_cons (i : ι) (is : List ι) (w : ι → Rat)
    (A : (i : ι) → W i → W i) (u v : V) :
    ip v (weightedRow (i :: is) w C A u) =
      w i * ip ((C i).map v) (A i ((C i).map u)) + ip v (weightedRow is w C A u) := by
  change ip v (addV _ (weightedRow is w C A u)) = _
  rw [ip_add_right, ip_smul_right, (C i).pairing]

theorem SA.weightedRow (w : ι → Rat) (h : ∀ i ∈ is, SA (A i)) :
    SA (weightedRow is w C A) := by
  intro u v
  induction is with
  | nil => rw [ip_symm _ v, ip_weightedRow_nil, ip_weightedRow_nil]
  | cons i is ih =>
    have ht := ih (fun j hj => h j (List.mem_cons_of_mem i hj))
    rw [ip_symm _ v, ip_weightedRow_cons, ip_weightedRow_cons, ht, ip_symm _ v,
      h i (by simp) ((C i).map u), ip_symm (A i ((C i).map u))]

theorem PSD.weightedRow (hw : ∀ i ∈ is, 0 ≤ w i) (h : ∀ i ∈ is, PSD (A i)) :
    PSD (weightedRow is w C A) := by
  intro u
  induction is with
  | nil => rw [q, ip_weightedRow_nil]; exact Rat.le_refl
  | cons i is ih =>
    have ht := ih (fun j hj => hw j (List.mem_cons_of_mem i hj))
      (fun j hj => h j (List.mem_cons_of_mem i hj))
    have hi := Rat.mul_nonneg (hw i (by simp)) (h i (by simp) ((C i).map u))
    simp only [q, ip_weightedRow_cons] at ht hi ⊢
    grind

theorem B_weightedRow (l : Rat) (is : List ι) (w : ι → Rat)
    (A D : (i : ι) → W i → W i) (u v : V) :
    B l (weightedRow is w C A) (weightedRow is w C D) u v =
      is.foldr (fun i z => w i * B l (A i) (D i) ((C i).map u) ((C i).map v) + z) 0 := by
  induction is with
  | nil =>
    change B _ _ _ _ _ = 0
    simp only [B, q, ip_weightedRow_nil]
    grind
  | cons i is ih =>
    rw [List.foldr_cons, ← ih]
    simp only [B, q, ip_weightedRow_cons, (C i).map_add, (C i).map_sub]
    grind

theorem InBall.weightedRow (hw : ∀ i ∈ is, 0 ≤ w i) (h : ∀ i ∈ is, InBall l (A i) (D i)) :
    InBall l (weightedRow is w C A) (weightedRow is w C D) := by
  intro u v
  rw [B_weightedRow]
  induction is with
  | nil => exact Rat.le_refl
  | cons i is ih =>
    rw [List.foldr_cons]
    have ht := ih (fun j hj => hw j (List.mem_cons_of_mem i hj))
      (fun j hj => h j (List.mem_cons_of_mem i hj))
    have hi := Rat.mul_nonneg (hw i (by simp))
      (h i (by simp) ((C i).map u) ((C i).map v))
    grind

theorem Sandwich.weightedRow (hw : ∀ i ∈ is, 0 ≤ w i)
    (h : ∀ i ∈ is, Sandwich l (A i) (D i)) :
    Sandwich l (weightedRow is w C A) (weightedRow is w C D) := by
  intro u
  induction is with
  | nil => simp only [q, ip_weightedRow_nil]; grind
  | cons i is ih =>
    have ht := ih (fun j hj => hw j (List.mem_cons_of_mem i hj))
      (fun j hj => h j (List.mem_cons_of_mem i hj))
    have hi := h i (by simp) ((C i).map u)
    have hlo := Rat.mul_le_mul_of_nonneg_left hi.1 (hw i (by simp))
    have hhi := Rat.mul_le_mul_of_nonneg_left hi.2 (hw i (by simp))
    simp only [q, ip_weightedRow_cons] at ht hlo hhi ⊢
    grind

/-- The norm estimate needs just the row evaluated on the tuple of identities. -/
theorem near_weightedRow_of_upper {c e : Rat} (he : 0 ≤ e)
    (hw : ∀ i ∈ is, 0 ≤ w i) (h : ∀ i ∈ is, Near e (A i) (D i))
    (hc : Upper c (weightedRow is w C (fun _ => id))) :
    Near (c * e) (weightedRow is w C A) (weightedRow is w C D) := by
  intro u
  have bound := Rat.mul_le_mul_of_nonneg_left (hc u) he
  clear hc
  have relative :
      -e * q (weightedRow is w C (fun _ => id)) u ≤
        q (weightedRow is w C A) u - q (weightedRow is w C D) u ∧
      q (weightedRow is w C A) u - q (weightedRow is w C D) u ≤
        e * q (weightedRow is w C (fun _ => id)) u := by
    clear bound
    induction is with
    | nil => simp only [q, ip_weightedRow_nil]; grind
    | cons i is ih =>
      have ht := ih (fun j hj => hw j (List.mem_cons_of_mem i hj))
        (fun j hj => h j (List.mem_cons_of_mem i hj))
      have hi := h i (by simp) ((C i).map u)
      have hlo := Rat.mul_le_mul_of_nonneg_left hi.1 (hw i (by simp))
      have hhi := Rat.mul_le_mul_of_nonneg_left hi.2 (hw i (by simp))
      simp only [q, ip_weightedRow_cons, N, id] at ht hlo hhi ⊢
      grind
  grind

end Row

def posSource (S : V → V) (u : V) : V := addV u (S u)

theorem B_posSource (S : V → V) (u v : V) :
    B (1/2) id (posSource S) u v =
      1/4 * N (addV u v) + 1/2 * N (subV v (smulV 2 (S u))) +
        1/2 * (N u - 4 * N (S u)) := by
  simp only [B, q, id, posSource, N, ip_add_left, ip_add_right, ip_sub_left,
    ip_sub_right, ip_smul_left, ip_smul_right, ip_symm u v, ip_symm (S u) v]
  grind

theorem inBall_posSource {S : V → V} (hs : ∀ u, 4 * N (S u) ≤ N u) :
    InBall (1/2) id (posSource S) := by
  intro u v
  rw [B_posSource]
  have h₁ := N_nonneg (addV u v)
  have h₂ := N_nonneg (subV v (smulV 2 (S u)))
  have h₃ := hs u
  grind

theorem inBall_scaledSource {S : V → V} (hr : 0 < r) (hs : ∀ u, 4 * N (S u) ≤ N u) :
    InBall (1/2) (scaleOp r id) (scaleOp r (posSource S)) :=
  (inBall_posSource hs).scaleOp (Rat.le_of_lt hr)

theorem sandwich_source (r : Rat) :
    Sandwich 1 (scaleOp r (id : V → V)) (scaleOp r id) := by
  intro u
  grind

#print axioms SA.scaleOp
#print axioms PSD.scaleOp
#print axioms B_scaleOp
#print axioms InBall.scaleOp
#print axioms inBall_scaleOp_iff
#print axioms Sandwich.scaleOp
#print axioms SA.weightedRow
#print axioms PSD.weightedRow
#print axioms B_weightedRow
#print axioms InBall.weightedRow
#print axioms Sandwich.weightedRow
#print axioms near_weightedRow_of_upper
#print axioms B_posSource
#print axioms inBall_posSource
#print axioms inBall_scaledSource
#print axioms sandwich_source

end CCV.Ball
