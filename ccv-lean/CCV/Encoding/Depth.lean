import CCV.Encoding.Route

namespace CCV.Encoding

open Model Words

variable {w n m i u d : Nat}

theorem depth_earlier (w m : Nat) (hi : i ≤ n) (f : Nat → BGate → Bool) :
    (earlier w n m i f).depth ≤ 4 * height w n m + 7 := by
  have hh := height_spec w n m
  have he (j : Nat) (_ : j < i) :
      (atRow w n m j fun g => .lit (f j g)).depth ≤ 3 * height w n m + 7 := by
    refine Nat.le_trans (depth_atRow (d := 0) (fun _ => Nat.le_refl 0)) ?_
    omega
  exact Nat.le_trans (depth_anyTree_of_le (h := height w n m) (by omega) he) (by omega)

theorem depth_available (w m : Nat) (hi : i ≤ n) (p : Nat) :
    (available w n m i p).depth ≤ 4 * height w n m + 9 := by
  have hp := depth_earlier w m hi (fun j g => decide (Produces j g p))
  have hc := depth_earlier w m hi (fun _ g => decide (p ∈ g.refs))
  simp only [available, Expr.depth]
  omega

theorem depth_onRefs (g : BGate) {f : Nat → Expr} (hf : ∀ p, (f p).depth ≤ d) :
    (onRefs g f).depth ≤ d + 1 := by
  cases g with
  | pad | input _ | const _ => exact Nat.zero_le _
  | copy p | neg p | drop p => exact Nat.le.step (hf p)
  | cmp p q => exact Nat.succ_le_succ (Nat.max_le.mpr ⟨hf p, hf q⟩)

theorem depth_rowTest (w m : Nat) (hi : i ≤ n) :
    (rowTest w n m i).depth ≤ 6 * height w n m + 15 := by
  have hl (g : BGate) : (localTest w n m i g).depth ≤ 4 * height w n m + 11 := by
    have h := depth_onRefs g (depth_available w m hi)
    simp only [localTest, Expr.depth]
    omega
  exact Nat.le_trans (depth_atRow (w := w) (n := n) (m := m) (i := i) hl) (by omega)

theorem depth_checkRows (w n m : Nat) :
    (checkRows w n m).depth ≤ 7 * height w n m + 15 := by
  have hh := height_spec w n m
  exact Nat.le_trans (depth_allTree_of_le (show n ≤ 2 ^ height w n m by omega)
    (fun _ hi => depth_rowTest w m (Nat.le_of_lt hi))) (by omega)

theorem depth_cmpBit (w n m i : Nat) : (cmpBit w i).depth ≤ height w n m + 1 := by
  have hh := height_spec w n m
  exact depth_eqBits_of_le _ 3 _ (by omega)

theorem depth_limitTest (w n m s : Nat) :
    (limitTest w n m s).depth ≤ 11 * height w n m + 9 := by
  exact Nat.le_trans (Counter.depth_fits (n := n) (height w n m) s
    (fun i _ => depth_cmpBit w n m i)) (by omega)

theorem depth_accept (w n m s : Nat) : (accept w n m s).depth ≤ 11 * height w n m + 16 := by
  have h₁ := depth_checkRows w n m
  have h₂ := depth_limitTest w n m s
  rw [accept, Expr.depth]
  omega

theorem depth_rejectBits (w n m s len : Nat) :
    (rejectBits w n m s len).depth ≤ 11 * height w n m + 17 := by
  rw [rejectBits, Expr.depth, acceptBits]
  split
  · exact Nat.succ_le_succ (depth_accept w n m s)
  · exact Nat.succ_le_succ (Nat.zero_le _)

theorem depth_predMask (w n m i u p : Nat) :
    (predMask w n m i u p).depth ≤ 3 * height w n m + 7 := by
  unfold predMask
  refine Nat.le_trans (depth_atRow (d := 0) (fun _ => Nat.le_refl 0)) ?_
  omega

theorem depth_route (w m i u : Nat) {data : Nat → Expr}
    (hd : ∀ p, p < 2*n → (data p).depth ≤ d) :
    (route w n m i u data).depth ≤ max (3 * height w n m + 7) d + height w n m + 1 := by
  have hh := height_spec w n m
  rw [Nat.add_right_comm]
  apply depth_anyTree_of_le (show 2*n ≤ 2 ^ height w n m by omega)
  intro p hp
  have := hd p hp
  have := depth_predMask w n m i u p
  rw [Expr.depth]
  omega

theorem depth_loadBit (w n m i : Nat) : (loadBit w n m i).depth ≤ 2 * height w n m + 4 := by
  have hh := height_spec w n m
  rw [show 2 * height w n m + 4 = height w n m + 4 + height w n m by omega]
  apply depth_anyTree_of_le (show m ≤ 2 ^ height w n m by omega)
  intro k _
  have := depth_isRow w n m i (.input k)
  simp only [Expr.depth]
  omega

#print axioms depth_checkRows
#print axioms depth_accept
#print axioms depth_route

end CCV.Encoding
