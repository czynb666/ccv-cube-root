import CCV.IndexExpr.Port
import CCV.IndexExpr.Shape
import CCV.BooleanGraph

namespace CCV.LayerCursor
open IndexExpr SeriesDag RowLayout
open IndexExpr.Shape (dim)

/-- Agreement of the original wiring, depth parameter and output numbering.
    This also permits the canonical shape to forget unrepresented metadata. -/
structure Represents (S : Shape) (z w n m cap : Nat) : Prop where
  records : dim S.n z = n
  graph : S.family z = Encoded.graph w n m cap
  depth : Encoded.depthBound (dim S.w z) (dim S.n z) (dim S.m z) (dim S.cap z) =
    Encoded.depthBound w n m cap
  address : ∀ q : Port, q.address (dim S.w z) (dim S.n z) (dim S.m z) (dim S.cap z) =
    q.address w n m cap

theorem represents_self (S : Shape) (z : Nat) :
    Represents S z (dim S.w z) (dim S.n z) (dim S.m z) (dim S.cap z) :=
  ⟨rfl, rfl, rfl, fun _ => rfl⟩

namespace Normalize
open Encoding.Counter

private theorem tree_eq (h n : Nat) (f g : Nat → Words.Expr)
    (he : ∀ i, i < n → f i = g i) : tree h n f = tree h n g := by
  induction h generalizing n f g with
  | zero =>
    rw [tree, tree]
    by_cases hn : n = 0
    · rw [ite_eq_left hn, ite_eq_left hn]
    · rw [he 0 (Nat.pos_of_ne_zero hn)]
  | succ h ih =>
    let l := min n (2^h)
    have hl : l ≤ n := Nat.min_le_left _ _
    rw [tree, tree, ih l f g (fun i hi => he i (Nat.lt_of_lt_of_le hi hl)),
      ih (n-l) (fun i => f (l+i)) (fun i => g (l+i)) (fun i hi => he _ (by omega))]

/-- Even the syntax of the row checker ignores capacity bits above the
    record count. Extensional equality on legal descriptions would not
    be sufficient to identify a gate generator. -/
theorem accept (w n m cap : Nat) :
    Encoding.accept w n m (min n cap) = Encoding.accept w n m cap := by
  have ht := tree_eq (Encoding.height w n m) n
    (fun i => .lit (decide (i < min n cap))) (fun i => .lit (decide (i < cap)))
    (fun i hi => by simp only [Nat.lt_min, hi, true_and])
  unfold Encoding.accept Encoding.limitTest fits sumBits
  rw [ht]

private theorem schedule_eq (w n m cap : Nat) :
    schedule w n m (min n cap) = schedule w n m cap := by
  funext t i j
  cases t with
  | zero => rfl
  | succ t =>
    rw [schedule, schedule]
    split
    · rfl
    split
    · rfl
    simp only [display, accept]

private theorem field_eq (w n : Nat) : field (field w n) n = field w n := by
  cases n <;> simp [field]

theorem graph (w n m cap : Nat) :
    Encoded.graph (field w n) n m (min n cap) = Encoded.graph w n m cap := by
  have hc : circuit (field w n) n m (min n cap) = circuit w n m cap := by
    unfold circuit dag plan
    rw [field_eq, schedule_eq]
  rw [Encoded.graph, Encoded.graph, hc]
  unfold Encoded.suffixB terminal
  rw [field_eq, Nat.min_eq_right (Nat.min_le_left n cap)]

theorem depth (w n m cap : Nat) :
    Encoded.depthBound (field w n) n m (min n cap) = Encoded.depthBound w n m cap := by
  unfold Encoded.depthBound latency
  rw [field_eq, Nat.min_eq_right (Nat.min_le_left n cap)]

theorem address (w n m cap : Nat) (q : Port) :
    q.address (field w n) n m (min n cap) = q.address w n m cap := by
  cases q with
  | flag => simp only [Port.address, flag, field_eq]
  | present => simp only [Port.address, Encoded.present, terminal, field_eq]
  | value => simp only [Port.address, Encoded.valuePin, field_inputs, cost, field_eq,
      Nat.min_eq_right (Nat.min_le_left n cap)]

#print axioms accept
#print axioms graph
#print axioms depth
#print axioms address

end Normalize
end CCV.LayerCursor
