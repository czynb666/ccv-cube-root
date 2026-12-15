import CCV.Sharing.PatchDefs
import CCV.Sharing.Rules

namespace CCV.Sharing
open Words Replay

variable {v : Trace} {ρ : Env} {b d h w : Nat} {src : Bus} {e t : Expr}

theorem slots_pos (h : Nat) : 0 < slots h := by
  unfold slots
  rw [Nat.pow_succ]
  have := Nat.two_pow_pos h
  omega

theorem slots_step (h : Nat) : slots (h+1) = slots h + slots h + 1 := by
  unfold slots
  rw [Nat.pow_succ _ (h+1)]
  have := Nat.two_pow_pos (h+1)
  omega

theorem root_lt (b h : Nat) : root b h < b + slots h := by
  unfold root
  have := slots_pos h
  omega

theorem Models.mono (hm : Models v ρ b d src e t) {b' d' : Nat} (hb : b ≤ b') (hd : d ≤ d') :
    Models v ρ b' d' src e t := by
  induction hm with
  | lit => exact .lit _
  | var h => exact .var (h.mono hb hd)
  | and _ _ l r => exact .and l r
  | or _ _ l r => exact .or l r
  | xor _ _ l r => exact .xor l r
  | not _ i => exact .not i

private def Correct (v : Trace) (b d h : Nat) (g : Nat → Gate) (c : Bool) : Prop :=
  (∀ i, i < slots h → Legal (b+i) (g i) → Eqn v (b+i) (g i)) →
  (∀ i, i < slots h → Legal (b+i) (g i)) ∧
    v.val (root b h) = c ∧ v.dep (root b h) ≤ d + h + 1

private theorem pad_ok {g : Gate} {c : Bool} (hl : Legal (root b h) g)
    (hv : Eqn v (root b h) g → v.val (root b h) = c ∧ v.dep (root b h) ≤ d+h+1) :
    Correct v b d h (padGate h g) c := by
  intro he
  refine ⟨?_, hv ?_⟩
  · intro i _
    unfold padGate
    split
    next e => subst i; exact hl
    next => trivial
  · have := slots_pos h
    have e := he (slots h - 1) (by omega)
    simp only [padGate, ite_true] at e
    exact e hl

private theorem node_ok {l r : Nat → Gate} {x y : Bool} (op : Op)
    (hl : Correct v b d h l x) (hr : Correct v (b+slots h) d h r y) :
    Correct v b d (h+1) (nodeGate h b op l r) (op.eval x y) := by
  intro he
  have hs := slots_step h
  have el : ∀ i, i < slots h → Legal (b+i) (l i) → Eqn v (b+i) (l i) := by
    intro i hi
    simpa only [nodeGate, ite_eq_left hi] using he i (by omega)
  have er : ∀ i, i < slots h → Legal (b+slots h+i) (r i) → Eqn v (b+slots h+i) (r i) := by
    intro i hi
    simpa only [nodeGate, ite_eq_right (show ¬ slots h+i < slots h by omega),
      ite_eq_left (show slots h+i < slots h+slots h by omega), Nat.add_sub_cancel_left,
      ← Nat.add_assoc] using he (slots h+i) (by omega)
  obtain ⟨sl,vl,dl⟩ := hl el
  obtain ⟨sr,vr,dr⟩ := hr er
  have ll := root_lt b h
  have lr := root_lt (b+slots h) h
  have safe : ∀ i, i < slots (h+1) → Legal (b+i) (nodeGate h b op l r i) := by
    intro i hi
    unfold nodeGate
    split
    next h0 => exact sl i h0
    next h0 =>
      split
      next h1 =>
        have a := sr (i-slots h) (by omega)
        rwa [Nat.add_assoc, Nat.add_sub_of_le (Nat.le_of_not_lt h0)] at a
      next => exact And.intro (by omega : root b h < b+i) (by omega : root (b+slots h) h < b+i)
  have z : slots h + slots h < slots (h+1) := by omega
  have a := he _ z (safe _ z)
  simp only [nodeGate, ite_eq_right (show ¬ slots h + slots h < slots h by omega),
    Nat.lt_irrefl, ite_false, Eqn, Gate.fold, vl, vr] at a
  have e : root b (h+1) = b + (slots h + slots h) := by unfold root; omega
  rw [e]
  exact ⟨safe, a.1, by have := a.2; omega⟩

private theorem slot_ok {a : Nat} (hm : Models v ρ b d src e t) (hh : e.depth ≤ h)
    (hb : b ≤ a) : Correct v a d h (slot src h e a) (t.eval ρ) := by
  induction hm generalizing h a with
  | lit c =>
    rw [slot]
    apply pad_ok (by trivial)
    intro a
    exact ⟨a.1, by rw [a.2]; exact Nat.zero_le _⟩
  | @var i e hbit =>
    rw [slot]
    have lt : src i < root a h := Nat.lt_of_lt_of_le hbit.lt (Nat.le_trans hb (Nat.le_add_right _ _))
    refine pad_ok ?_ ?_
    · exact And.intro lt lt
    intro a
    simp only [Eqn, Gate.fold, Op.eval, hbit.eval, Bool.and_self, Nat.max_self] at a
    exact ⟨a.1, by have := hbit.depth; omega⟩
  | and l r il ir =>
    cases h with
    | zero => simp [Expr.depth] at hh
    | succ h =>
      simp only [Expr.depth] at hh
      rw [slot, Expr.eval]
      exact node_ok .and (il (by omega) hb) (ir (by omega) (Nat.le_trans hb (Nat.le_add_right _ _)))
  | or l r il ir =>
    cases h with
    | zero => simp [Expr.depth] at hh
    | succ h =>
      simp only [Expr.depth] at hh
      rw [slot, Expr.eval]
      exact node_ok .or (il (by omega) hb) (ir (by omega) (Nat.le_trans hb (Nat.le_add_right _ _)))
  | xor l r il ir =>
    cases h with
    | zero => simp [Expr.depth] at hh
    | succ h =>
      simp only [Expr.depth] at hh
      rw [slot, Expr.eval]
      exact node_ok .xor (il (by omega) hb) (ir (by omega) (Nat.le_trans hb (Nat.le_add_right _ _)))
  | not l il =>
    cases h with
    | zero => simp [Expr.depth] at hh
    | succ h =>
      simp only [Expr.depth] at hh
      rw [slot, Expr.eval]
      simpa only [Op.eval, Bool.and_self] using node_ok (h := h) .nand
        (il (by omega) hb) (il (by omega) (Nat.le_trans hb (Nat.le_add_right _ _)))

theorem patch_spec (hm : Models v ρ b d src e t) (hh : e.depth ≤ h) :
    Spec v b (patch h e src) (slots h) (fun a => Bit v ρ (b+slots h) (d+h+1) a t) := by
  intro a
  obtain ⟨s,u,z⟩ := slot_ok hm hh (Nat.le_refl b) (fun i hi => a i hi hi)
  exact ⟨rfl, s, root_lt b h, u, z⟩

theorem patches_spec {x y : Word} (hm : ∀ i, i < w → Models v ρ b d src (x i) (y i))
    (hh : Shallow w x h) : Spec v b (patches w h x src) (w*slots h)
      (fun a => Rep v ρ (b+w*slots h) (d+h+1) w a y) := by
  apply Spec.par (fun i a => Bit v ρ (b+w*slots h) (d+h+1) a (y i))
  intro i hi
  have h1 := (hm i hi).mono (Nat.le_add_right b (i*slots h)) (Nat.le_refl d)
  apply (patch_spec h1 (hh i hi)).map
  intro j hj
  have le := Nat.mul_le_mul_right (slots h) hi
  rw [Nat.succ_mul] at le
  exact hj.mono (by omega) (Nat.le_refl _)

#print axioms Spec.seq
#print axioms Spec.par
#print axioms patch_spec
#print axioms patches_spec

end CCV.Sharing
