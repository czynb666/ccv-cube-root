import CCV.MixedProbe.Probe

namespace CCV.MixedProbe

open Words Sharing Replay Encoding.Extra.Mixed
open MixedInput (inputs height)
open MixedSchedule.Route (PanelWires)

variable {v : Trace} {z h d : Nat}

/- A patch can be placed after an arbitrary prefix, not necessarily a layer
   of the same height. Its root dominates even the unused padding gates. -/
private def Peak (v : Trace) (z h : Nat) (g : Nat → Gate) : Prop :=
  (∀ j, j < slots h → Eqn v (z+j) (g j)) →
  ∀ j, j < slots h → v.dep (z+j) ≤ v.dep (root z h)

private theorem peak_pad (g : Gate) : Peak v z h (padGate h g) := by
  intro eq j hj
  by_cases e : j = slots h - 1
  · subst j; exact Nat.le_refl _
  · rw [(eq j hj).2, padGate, ite_eq_right e]
    exact Nat.zero_le _

private theorem peak_join {l r : Nat → Gate} (op : Op)
    (hl : Peak v z h l) (hr : Peak v (z+slots h) h r) :
    Peak v z (h+1) (nodeGate h z op l r) := by
  intro eq j hj
  have hs := slots_step h
  have hd := (eq (slots h + slots h) (by omega)).2
  simp only [nodeGate, ite_eq_right (show ¬ slots h + slots h < slots h by omega),
    Nat.lt_irrefl, ite_false, Gate.fold] at hd
  rw [show root z (h+1) = z + (slots h + slots h) by unfold root; omega]
  by_cases e : j < slots h
  · have he : ∀ a, a < slots h → Eqn v (z+a) (l a) := by
      intro a ha
      simpa only [nodeGate, ite_eq_left ha] using eq a (by omega)
    have := hl he j e
    omega
  by_cases e' : j < slots h + slots h
  · have he : ∀ a, a < slots h → Eqn v (z+slots h+a) (r a) := by
      intro a ha
      simpa only [nodeGate, ite_eq_right (show ¬ slots h+a < slots h by omega),
        ite_eq_left (show slots h+a < slots h+slots h by omega), Nat.add_sub_cancel_left,
        ← Nat.add_assoc] using eq (slots h+a) (by omega)
    have hb := hr he (j-slots h) (by omega)
    rw [Nat.add_assoc, Nat.add_sub_of_le (Nat.le_of_not_lt e)] at hb
    omega
  rw [show j = slots h + slots h by omega]
  exact Nat.le_refl _

private theorem peak_slot (v : Trace) (src : Bus) (z h : Nat) (e : Expr) :
    Peak v z h (slot src h e z) := by
  induction h generalizing z e with
  | zero =>
    intro _ j hj
    change j < 1 at hj
    rw [show j = 0 by omega]
    exact Nat.le_refl _
  | succ h ih =>
    cases e <;> rw [slot]
    · exact peak_pad _
    · exact peak_pad _
    all_goals exact peak_join _ (ih _ _) (ih _ _)

variable {m n k : Nat} {b : Data m n (k+1)} {raw : Bus} {panel : RowLayout.Grid}
    {i : Nat} {x y : Fin (k+1)} {f : Test k}

theorem probe_all_depth (hr : Rep v b.env z d (inputs m n (k+1)) raw Expr.var)
    (hp : PanelWires v b.env z d b panel) (he : Exec v z (probeB m n i x y f raw panel z)) :
    ∀ j, j < cost m n (k+1) → v.dep (z+j) ≤ d + delay m n (k+1) := by
  obtain ⟨hs, safe, _, ha, _⟩ := (probe_total hr hp i x y f).run he
  intro j hj
  refine Nat.le_trans (peak_slot v (cables m n (k+1) raw panel) z (height m n (k+1))
    (Encoding.Circuit.clip (span m n (k+1)) (formula m n i x y f)) ?_ j hj) ha.depth
  intro a h
  have hl : a < (probeB m n i x y f raw panel z).size := by rw [hs]; exact h
  exact he a hl (safe a hl)

#print axioms probe_all_depth

end CCV.MixedProbe
