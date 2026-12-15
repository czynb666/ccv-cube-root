import CCV.SeriesDag.Layout

namespace CCV.SeriesDag
open Sharing Series

namespace Layout

def rowN (m : Nat) := signals m * slots (height m)

def rowB (m : Nat) (u : Bus) (i : Nat) :=
  patches (signals m) (height m) (body m) (rowView m u i)

variable {v : Trace} {b d m : Nat} {u : Bus} {x ρ : Env} {a : Nat → Bus}

theorem models (hp : ∀ i, Bit v x b d (u i) (.var i)) (e : Words.Expr) :
    Models v x b d u e e := by
  induction e with
  | lit => exact .lit _
  | var i => exact .var (hp i)
  | and _ _ l r => exact .and l r
  | or _ _ l r => exact .or l r
  | xor _ _ l r => exact .xor l r
  | not _ l => exact .not l

theorem rows_spec (h : Rep v x b d (layoutBits m) u Words.Expr.var) :
    Spec v b (parB m (rowN m) (rowB m u)) (m*rowN m) (fun a => ∀ i, i < m →
      Rep v (rowView m x i) (b+m*rowN m) (d+height m+1) (signals m) (a i) (body m)) := by
  apply Spec.par (fun i r => Rep v (rowView m x i) (b+m*rowN m) (d+height m+1)
    (signals m) r (body m))
  intro i hi
  have hp (j : Nat) : Bit v (rowView m x i) (b+i*rowN m) d (rowView m u i j) (.var j) := by
    have lt := lane_bound hi (Nat.mod_lt j (show 0 < stride m by unfold stride; omega))
    have t := h _ lt
    exact ⟨Nat.lt_of_lt_of_le t.lt (Nat.le_add_right _ _), t.eval, t.depth⟩
  apply (patches_spec (fun j _ => models hp (body m j)) (shallow m)).map
  exact fun _ hr => hr.mono (Mantissa.end_lane hi b (rowN m)) (Nat.le_refl _)

theorem knows (h : ∀ i, i < m → Rep v (rowView m x i) b d (signals m) (a i) (body m)) :
    Knows v ρ b d m (collect m a) (readLayout m x) := by
  have bit (i : Nat) (hi : i < m) (t : Nat) (ht : t < signals m) :
      Bit v ρ b d (a i t) (.lit ((body m t).eval (rowView m x i))) :=
    let r := h i hi t ht; ⟨r.lt,r.eval,r.depth⟩
  constructor
  · intro i hi
    rw [readLayout, ← eval_plus]
    exact bit i hi 0 (by unfold signals; omega)
  · intro i hi
    rw [readLayout, ← eval_minus]
    exact bit i hi 1 (by unfold signals; omega)
  · intro i hi j hj
    rw [readLayout, ← eval_inv]
    have e : body m (2+j) = inv (rounds m) j := by
      unfold body
      repeat' split
      all_goals first | omega | congr 1; omega
    rw [← e]
    exact bit i hi _ (by unfold signals; omega)
  · intro i hi j hj
    rw [readLayout, ← eval_lhs]
    have e : body m (2+m+j) = lhs (rounds m) j := by
      unfold body
      repeat' split
      all_goals first | omega | congr 1; omega
    rw [← e]
    exact bit i hi _ (by unfold signals; omega)
  · intro i hi j hj
    rw [readLayout, ← eval_rhs]
    have e : body m (2+m+m+j) = rhs (rounds m) j := by
      unfold body
      repeat' split
      all_goals first | omega | congr 1; omega
    rw [← e]
    exact bit i hi _ (by unfold signals; omega)

end Layout

def decodeB (m : Nat) (u : Bus) : Build Pins :=
  seqB (parB m (Layout.rowN m) (Layout.rowB m u)) fun a => pureB (Layout.collect m a)

def decodeN (m : Nat) := m * Layout.rowN m
def decodeD (m : Nat) := Layout.height m + 1

/-- Read all tags and both parent indices from existing gates. The symbolic
    environment of the consumer need not be the one used in this prefix. -/
theorem decode_spec {v : Trace} {ρ x : Env} {b d m : Nat} {u : Bus}
    (h : Rep v x b d (layoutBits m) u Words.Expr.var) :
    Spec v b (decodeB m u) (decodeN m) (fun p =>
      Knows v ρ (b+decodeN m) (d+decodeD m) m p (readLayout m x)) := by
  rw [decodeD, ← Nat.add_assoc d]
  exact Spec.seq (m := 0) (Layout.rows_spec h) fun _ ha => Spec.pure (Layout.knows ha)

#print axioms decode_spec

end CCV.SeriesDag
