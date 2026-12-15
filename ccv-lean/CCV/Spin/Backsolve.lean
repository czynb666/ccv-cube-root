import CCV.Spin.Convolution
import CCV.Spin.ActionPositive

namespace CCV.Spin.Box

open CCV.Ball

variable {L n : Nat} {V : Type} [Space V] (R : Rep n V) (C : Nat → Mat n) (s : Mat n)

def sweep (y x : Box L V) : Box L V :=
  complete L (fun k => R.op (inv (C 0)) (subV (read k y) (vsum (term R C x k) k)))
    (R.op (inv s) (project y))

def passes (y x : Box L V) : Nat → Box L V
  | 0 => x
  | j+1 => sweep R C s y (passes y x j)

/-- A finite triangular solve, used only on the proof space. -/
def backsolve (y : Box L V) : Box L V := passes R C s y y (L+1)

private theorem total_congr {m : Nat} {f g : Nat → Rat} (h : ∀ i, i < m → f i = g i) :
    total m f = total m g := by
  induction m with
  | zero => rfl
  | succ m ih => rw [total, total, ih (fun i hi => h i (by omega)), h m (by omega)]

theorem sweep_agree {x w : Box L V} (y : Box L V) {k : Nat} (hk : k ≤ L)
    (h : ∀ i, i < k → read i x = read i w) :
    read k (sweep R C s y x) = read k (sweep R C s y w) := by
  have e : vsum (term R C x k) k = vsum (term R C w k) k := by
    apply R.ext; intro t
    rw [ip_vsum, ip_vsum]
    apply total_congr; intro i hi; rw [term, term, h i hi]
  rw [sweep, sweep, read_complete hk, read_complete hk, e]

theorem passes_agree (y x w : Box L V) (m : Nat) {k : Nat} (hk : k ≤ L) (h : k < m) :
    read k (passes R C s y x m) = read k (passes R C s y w m) := by
  induction m generalizing k with
  | zero => omega
  | succ m ih =>
    rw [passes, passes]
    exact sweep_agree R C s y hk (fun i hi => ih (by omega) (by omega))

theorem passes_unique (y x w : Box L V) :
    passes R C s y x (L+1) = passes R C s y w (L+1) := by
  apply ext_project R (fun k hk => passes_agree R C s y x w _ hk (Nat.lt_succ_of_le hk))
  simp only [passes, sweep, project_complete R]

theorem sweep_fixed (y : Box L V) : sweep R C s y (backsolve R C s y) = backsolve R C s y := by
  have h (m : Nat) : sweep R C s y (passes R C s y y m) =
      passes R C s y (sweep R C s y y) m := by
    induction m with
    | zero => rfl
    | succ m ih => rw [passes, passes, ih]
  exact (h (L+1)).trans (passes_unique R C s y _ _)

theorem fixed_iff (hc : det (C 0) ≠ 0) (hs : det s ≠ 0) (y x : Box L V) :
    sweep R C s y x = x ↔ lift R C s x = y := by
  have ic := R.inv_pair hc
  have is := R.inv_pair hs
  constructor
  · intro h
    apply ext_project R
    · intro k hk
      have he := congrArg (read k) h
      rw [sweep, read_complete hk] at he
      rw [read_lift R C s hk, conv_split, ← he, ic.1]
      apply R.ext; intro t; rw [ip_add_right, ip_sub_right]; grind
    · have he := congrArg project h
      rw [sweep, project_complete R] at he
      rw [project_lift, ← he, is.1]
  · rintro rfl
    apply ext_project R
    · intro k hk
      rw [sweep, read_complete hk, read_lift R C s hk, conv_split]
      have hh (a b : V) : subV (addV a b) a = b := by
        apply R.ext; intro t; rw [ip_sub_right, ip_add_right]; grind
      rw [hh, ic.2]
    · rw [sweep, project_complete R, project_lift, is.2]

theorem lift_inv (L : Nat) (hc : det (C 0) ≠ 0) (hs : det s ≠ 0) :
    InvPair (lift (L := L) R C s) (backsolve R C s) := by
  refine ⟨fun y => (fixed_iff R C s hc hs y _).mp (sweep_fixed R C s y), ?_⟩
  intro x
  let y := lift R C s x
  have h := (fixed_iff R C s hc hs y x).mpr rfl
  have e (m : Nat) : passes R C s y x m = x := by
    induction m with
    | zero => rfl
    | succ m ih => rw [passes, ih, h]
  exact (passes_unique R C s y y x).trans (e _)

theorem chain_inverse {D e : Rat} {k : Nat} {A : Mat n}
    (h : Chain .series D e k (diag (L := L) (R.op A)) (lift R C s))
    (ha : R.PD A) (hc : R.PD (C 0)) (hs : R.PD s) :
    Chain .series D e k (diag (L := L) (R.op (inv A))) (backsolve R C s) := by
  have hlow : Lower 0 (R.op A) := by
    intro u; rw [Rat.zero_mul]; exact R.pd_psd ha u
  exact h.inverse ((layout L V).sa (diagonal _) (R.op_sa _))
    (((layout L V).lower (diagonal _) hlow).psd Rat.le_refl) (fun he => nomatch he)
    (diag_inv (R.inv_pair_of_pd ha))
    (lift_inv R C s L (Rat.ne_of_gt (R.det_pos hc)) (Rat.ne_of_gt (R.det_pos hs)))

#print axioms passes_unique
#print axioms fixed_iff
#print axioms lift_inv
#print axioms chain_inverse

end CCV.Spin.Box
