import CCV.NamedCursor.Layout

namespace CCV.NamedCursor.Clip
open NamedGraph Encoding.Counter

private theorem tree_eq (h n : Nat) {x y : Nat → Words.Expr}
    (same : ∀ i, i < n → x i = y i) : tree h n x = tree h n y := by
  induction h generalizing n x y with
  | zero =>
    rw [tree, tree]
    by_cases hn : n = 0
    · simp only [hn, ite_true]
    · rw [same 0 (by omega)]
  | succ h ih =>
    rw [tree, tree]
    congr 1
    · exact ih _ (fun i hi => same i (Nat.lt_of_lt_of_le hi (Nat.min_le_left ..)))
    · exact ih _ (fun i hi => same _ (by omega))

theorem fits_eq (h n k s : Nat) (f : Nat → Words.Expr) (hk : n ≤ k) :
    fits h n (min k s) f = fits h n s f := by
  have t := tree_eq h n (x := fun i => .lit (decide (i < min k s)))
    (y := fun i => .lit (decide (i < s))) (by
      intro i hi
      by_cases e : i < s
      · simp [e, show i < min k s by omega]
      · simp [e, show ¬ i < min k s by omega])
  rw [fits, fits, sumBits, sumBits, sumBits, t]

private theorem schedule_eq (w n m s : Nat) :
    RowLayout.schedule w n m (min n s) = RowLayout.schedule w n m s := by
  funext t i j
  cases t with
  | zero => rfl
  | succ t =>
    rw [RowLayout.schedule, RowLayout.schedule]
    split
    · rfl
    split
    · rfl
    simp only [RowLayout.display, Encoding.accept, Encoding.limitTest, fits_eq _ n n s _ (Nat.le_refl _)]

private theorem layout_eq (w n m s : Nat) :
    RowLayout.circuit w n m (min n s) = RowLayout.circuit w n m s := by
  unfold RowLayout.circuit RowLayout.dag RowLayout.plan
  rw [schedule_eq]

theorem core_eq (m w n s : Nat) : core m w n (min (rows w n) s) = core m w n s := by
  unfold core SeriesDag.Encoded.graph SeriesDag.Encoded.suffixB
  rw [layout_eq, Nat.min_eq_right (Nat.min_le_left ..)]

theorem front_eq (m w n s : Nat) : front m w n (min (rows w n) s) = front m w n s := by
  have h : signal m w n (min (rows w n) s) = signal m w n s := by
    funext j
    simp only [signal, Encoding.Extra.Named.accept, fits_eq _ n (rows w n) s _ (Nat.le_add_left ..)]
  simp only [front, bus, h]

private theorem feed_eq (m w n s : Nat) : feed m w n (min (rows w n) s) = feed m w n s := by
  funext i
  simp only [feed, value, front_eq, port, SeriesDag.Encoded.values_eq, SeriesDag.Encoded.valuePin,
    Nat.min_eq_right (Nat.min_le_left (rows w n) s)]

/-- Clipping the capacity does not merely preserve evaluations. It leaves the
    physical DAG unchanged, including the accept and padding slots. -/
theorem raw_eq (m w n s : Nat) : raw m w n (min (rows w n) s) = raw m w n s := by
  rw [raw, body, front_eq, core_eq, feed_eq]
  rfl

#print axioms fits_eq
#print axioms core_eq
#print axioms front_eq
#print axioms raw_eq

end CCV.NamedCursor.Clip
