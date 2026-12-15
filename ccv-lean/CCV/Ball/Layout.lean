import CCV.Ball.Chain

namespace CCV.Ball

def total : Nat → (Nat → Rat) → Rat
  | 0, _ => 0
  | n+1, f => total n f + f n

private theorem total_succ (n : Nat) (f : Nat → Rat) :
    total (n+1) f = total n f + f n := rfl

private theorem total_head (n : Nat) (f : Nat → Rat) :
    total (n+1) f = f 0 + total n (fun j => f (j+1)) := by
  induction n with
  | zero => rw [total, total, total, Rat.zero_add, Rat.add_zero]
  | succ n ih => rw [total_succ (n+1), ih, total_succ n, Rat.add_assoc]

private theorem total_mul (r : Rat) (n : Nat) (f : Nat → Rat) :
    r * total n f = total n (fun j => r * f j) := by
  induction n with
  | zero => exact Rat.mul_zero _
  | succ n ih => rw [total_succ, Rat.mul_add, ih, total_succ n]

private theorem total_congr {n : Nat} {f g : Nat → Rat} (h : ∀ i, i < n → f i = g i) :
    total n f = total n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total, total, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

private theorem total_le {n : Nat} {f g : Nat → Rat} (h : ∀ i, f i ≤ g i) :
    total n f ≤ total n g := by
  induction n with
  | zero => exact Rat.le_refl
  | succ n ih =>
    rw [total, total]
    exact Rat.le_trans (Rat.add_le_add_right.mpr ih) (Rat.add_le_add_left.mpr (h n))

/-- Product-space interface independent of the representation of vector arrays. -/
structure Layout (L : Nat) (V W : Type) [Space V] [Space W] where
  read : Nat → V → W
  star : V → W
  pair (u v : V) : ip u v = total (L+1) (fun k => ip (read k u) (read k v)) + ip (star u) (star v)

namespace Layout

variable {L : Nat} {V W : Type} [Space V] [Space W] (g : Layout L V W)
    {X S : V → V} {A : W → W} {c D e r : Rat}

def Diagonal (X : V → V) (A : W → W) : Prop :=
  (∀ k, k ≤ L → ∀ u, g.read k (X u) = A (g.read k u)) ∧ (∀ u, g.star (X u) = A (g.star u))

def Shift (S : V → V) : Prop :=
  (∀ u, N (g.read 0 (S u)) = 0) ∧
  (∀ k, k < L → ∀ u, g.read (k+1) (S u) = smulV (1/2) (g.read k u)) ∧
  (∀ u, g.star (S u) = smulV (1/8) (addV (g.read L u) (g.star u)))

theorem square (u : V) : N u = total (L+1) (fun k => N (g.read k u)) + N (g.star u) := g.pair u u

theorem test (h : g.Diagonal X A) (u v : V) : ip u (X v) =
    total (L+1) (fun k => ip (g.read k u) (A (g.read k v))) + ip (g.star u) (A (g.star v)) := by
  rw [g.pair, h.2]
  congr 1
  exact total_congr (fun i hi => by rw [h.1 i (Nat.le_of_lt_succ hi)])

theorem quad (h : g.Diagonal X A) (u : V) :
    q X u = total (L+1) (fun k => q A (g.read k u)) + q A (g.star u) := g.test h u u

theorem sa (h : g.Diagonal X A) (ha : SA A) : SA X := by
  intro u v
  rw [ip_symm (X u) v, g.test h, g.test h, ha (g.star u), ip_symm (A (g.star u))]
  congr 1
  exact total_congr (fun i _ => (ha _ _).trans (ip_symm _ _))

theorem lower (h : g.Diagonal X A) (ha : Lower c A) : Lower c X := by
  intro u
  rw [g.square, g.quad h, Rat.mul_add, total_mul]
  exact Rat.le_trans (Rat.add_le_add_right.mpr (total_le fun i => ha (g.read i u)))
    (Rat.add_le_add_left.mpr (ha (g.star u)))

theorem upper (h : g.Diagonal X A) (ha : Upper c A) : Upper c X := by
  intro u
  rw [g.square, g.quad h, Rat.mul_add, total_mul]
  exact Rat.le_trans (Rat.add_le_add_right.mpr (total_le fun i => ha (g.read i u)))
    (Rat.add_le_add_left.mpr (ha (g.star u)))

theorem err (h : g.Diagonal X A) (ha : Err e A) : Err e X :=
  ⟨g.lower h ha.1, g.upper h ha.2⟩

private theorem last_pair (u v : W) : 4 * N (smulV (1/8) (addV u v)) ≤ N u + N v := by
  have h := N_nonneg (subV u v)
  have hu := N_nonneg u
  have hv := N_nonneg v
  simp only [N, ip_smul_left, ip_smul_right, ip_sub_left, ip_sub_right,
    ip_add_left, ip_add_right] at h hu hv ⊢
  grind

theorem shift_contract (h : g.Shift S) (u : V) : 4 * N (S u) ≤ N u := by
  have hor : 4 * total (L+1) (fun k => N (g.read k (S u))) =
      total L (fun k => N (g.read k u)) := by
    rw [total_head, h.1, Rat.zero_add, total_mul]
    apply total_congr
    intro k hk
    rw [h.2.1 k hk]
    simp only [N, ip_smul_left, ip_smul_right]
    grind
  rw [g.square, Rat.mul_add, hor, g.square u, total_succ L, Rat.add_assoc, h.2.2]
  exact Rat.add_le_add_left.mpr (last_pair _ _)

theorem positive_source (h : g.Shift S) (hr : 0 < r) :
    Chain .series D e 0 (scaleOp r id) (scaleOp r (posSource S)) :=
  .seed ⟨r, S, hr, g.shift_contract h, rfl, rfl⟩

theorem negative_source {T : V → V} (h : g.Shift S) (hr : 0 < r)
    (ix : InvPair (scaleOp r id) X) (it : InvPair (scaleOp r (posSource S)) T) :
    Chain .series D e 0 X T := by
  have saId : SA (id : V → V) := fun _ _ => rfl
  have psId : PSD (id : V → V) := N_nonneg
  exact (g.positive_source h hr).inverse (saId.scaleOp r) (psId.scaleOp (Rat.le_of_lt hr))
    (by intro h'; cases h') ix it

end Layout

#print axioms Layout.sa
#print axioms Layout.lower
#print axioms Layout.err
#print axioms Layout.shift_contract
#print axioms Layout.positive_source
#print axioms Layout.negative_source

end CCV.Ball
