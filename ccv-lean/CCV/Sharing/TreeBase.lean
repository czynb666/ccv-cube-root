import CCV.Sharing.TreeDefs
import CCV.Sharing.Rules

namespace CCV.Sharing
open Words Replay

variable {v : Trace} {ρ : Env} {b d w n i m k : Nat} {x y : Word} {ax ay : Bus}
  {f : Nat → Word} {af : Nat → Bus}

/-- The right block starts after the left block, but neither depends on the other. -/
theorem wordTreeB_spec {join : Bus → Bus → Build Bus} {op : Word → Word → Word}
    {ae : Bus} {e : Word} (t : Nat)
    (hj : ∀ {B D a c u z}, Rep v ρ B D w a u → Rep v ρ B D w c z →
      Spec v B (join a c) m (fun r => Rep v ρ (B+m) (D+k) w r (op u z)))
    (he : Rep v ρ b d w ae e) (hf : ∀ j, j < n → Rep v ρ b d w (af j) (f j)) :
    Spec v b (wordTreeB join ae t n af) (wordTreeN t m)
      (fun r => Rep v ρ (b + wordTreeN t m) (d + t*k) w r (wordTree op e t n f)) := by
  induction t generalizing b n af f with
  | zero =>
    simp only [wordTreeB, wordTree, wordTreeN, Nat.pow_zero, Nat.sub_self,
      Nat.zero_mul, Nat.add_zero]
    apply Spec.pure
    split
    · exact he
    · exact hf 0 (by omega)
  | succ t ih =>
    rw [wordTreeB, wordTree, wordTreeN_succ, Nat.succ_mul t k, ← Nat.add_assoc d,
      ← Nat.add_assoc b, ← Nat.add_assoc (b + wordTreeN t m)]
    let l := min n (2^t)
    have hl := ih (n := l) he (fun j h => hf j (Nat.lt_of_lt_of_le h (Nat.min_le_left _ _)))
    refine Spec.seq hl ?_
    intro a ha
    have hb := Nat.le_add_right b (wordTreeN t m)
    have hr := ih (n := n-l) (af := fun j => af (l+j)) (f := fun j => f (l+j))
      (he.mono hb (Nat.le_refl d))
      (fun j h => (hf (l+j) (by omega)).mono hb (Nat.le_refl d))
    refine Spec.seq hr ?_
    intro c hc
    exact hj (ha.mono (Nat.le_add_right _ _) (Nat.le_refl _)) hc

/-- A literal at height zero has no source read and has depth exactly zero. -/
theorem treeLitB_spec (c : Bool) :
    Spec v b (treeLitB c) 1 (fun a => Bit v ρ (b+1) 0 a (.lit c)) := by
  intro h
  have hs : Safe b (treeLitB c b) := by
    intro j hj
    change j < 1 at hj
    have : j = 0 := by omega
    subst j
    exact True.intro
  have hv := h 0 (Nat.lt_succ_self 0) (Nat.lt_succ_self 0) (hs _ (Nat.lt_succ_self 0))
  exact ⟨rfl, hs, Nat.lt_succ_self b, hv.1, Nat.le_of_eq hv.2⟩

theorem partialRowB_spec {z : Nat} (hi : i < w) (hx : Rep v ρ b d w ax x)
    (hy : Rep v ρ b d w ay y) (hz : Bit v ρ b d z (.lit false)) :
    Spec v b (partialRowB w i ax (ay i) z) w
      (fun a => Rep v ρ (b+w) (d+1) (2*w) a (shiftedPartial w i x y)) := by
  intro h
  have hs : Safe b (partialRowB w i ax (ay i) z b) := by
    intro j hj
    exact And.intro (Nat.lt_of_lt_of_le (hx j hj).lt (Nat.le_add_right b j))
      (Nat.lt_of_lt_of_le (hy i hi).lt (Nat.le_add_right b j))
  refine ⟨rfl, hs, ?_⟩
  intro j _
  have hzero := hz.mono (Nat.le_add_right b w) (Nat.le_succ d)
  change Bit v ρ (b+w) (d+1)
    (if j < i+w then (if i ≤ j then b + (j-i) else z) else z)
    (if j < i+w then (if i ≤ j then .and (x (j-i)) (y i) else .lit false) else .lit false)
  split
  · split
    · have hj : j-i < w := by omega
      obtain ⟨he,hd⟩ := h (j-i) hj hj (hs _ hj)
      refine ⟨Nat.add_lt_add_left hj b, ?_, ?_⟩
      · change v.val (b+(j-i)) = (v.val (ax (j-i)) && v.val (ay i)) at he
        rw [he, (hx _ hj).eval, (hy _ hi).eval, Expr.eval]
      · change v.dep (b+(j-i)) = max (v.dep (ax (j-i))) (v.dep (ay i)) + 1 at hd
        have := (hx _ hj).depth
        have := (hy _ hi).depth
        omega
    · exact hzero
  · exact hzero

theorem shiftedPartialB_spec (hi : i < w) (hx : Rep v ρ b d w ax x)
    (hy : Rep v ρ b d w ay y) :
    Spec v b (shiftedPartialB w i ax ay) (shiftedPartialN w)
      (fun a => Rep v ρ (b + shiftedPartialN w) (d + shiftedPartialD)
        (2*w) a (shiftedPartial w i x y)) := by
  rw [shiftedPartialB, shiftedPartialN, ← Nat.add_assoc b]
  refine Spec.seq (treeLitB_spec (ρ := ρ) false) ?_
  intro z hz
  exact partialRowB_spec hi (hx.mono (Nat.le_succ b) (Nat.le_refl d))
    (hy.mono (Nat.le_succ b) (Nat.le_refl d)) (hz.mono (Nat.le_refl _) (Nat.zero_le _))

#print axioms wordTreeB_spec
#print axioms treeLitB_spec
#print axioms shiftedPartialB_spec

end CCV.Sharing
