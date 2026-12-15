import CCV.OutCursor.RouteRank
import CCV.BuildCursor.Core

namespace CCV.OutCursor.RoutePatch
open BuildCursor IndexExpr Sharing TreeCursor RouteRank

def wires (n : Nat) (A X : Bus) : Bus := fun t => if t < n then A t else X (t-n)

def clause (n r : Nat) : Words.Expr := .and (.var r) (.var (n+r))

/-- Freeze the left pin at the row computed from this query alone. The
    substitute bus need only give the same gate here, not at other slots. -/
private theorem freeze (n : Nat) (A X : Bus) (m off d b j : Nat) (hs : off+m ≤ n)
    (hd : m ≤ 2^d) :
    Fold.get false (wires n (fun _ => A (off + rank m d j)) X) (n+n) (clause n)
      m off (d+1) b j =
    Fold.get false (wires n A X) (n+n) (clause n) m off (d+1) b j := by
  induction m using Nat.strongRecOn generalizing off d b j with
  | ind m ih =>
    rcases show m = 0 ∨ m = 1 ∨ 1 < m by omega with rfl | rfl | hm
    · rw [Fold.get_zero, Fold.get_zero]
    · rw [Fold.get_one, Fold.get_one]
      simp only [clause, Encoding.Circuit.clip, ite_eq_left (show off < n+n by omega),
        ite_eq_left (show n+off < n+n by omega), slot, wires, ite_eq_left (show off < n by omega),
        ite_eq_right (show ¬n+off < n by omega), nodeGate]
      split
      · unfold padGate
        split
        · rename_i h
          rw [h, singleton, Nat.add_zero]
        · rfl
      · rfl
    cases d with
    | zero => rw [Nat.pow_zero] at hd; omega
    | succ d =>
      rw [Nat.pow_succ] at hd
      by_cases hl : j < slots (d+1)
      · rw [Fold.get_left hm hl, Fold.get_left hm hl, left m d j hl]
        exact ih _ (by omega) off d b j (by omega) (by omega)
      by_cases hr : j < slots (d+1) + slots (d+1)
      · have le := Nat.le_of_not_lt hl
        rw [Fold.get_right hm le hr, Fold.get_right hm le hr, right m d j le, ← Nat.add_assoc]
        exact ih _ (by omega) _ d _ _ (by omega) (by omega)
      rw [Fold.get_root hm (Nat.le_of_not_lt hr), Fold.get_root hm (Nat.le_of_not_lt hr)]

private def atOffset (x : Wire) : Expr 6 := x.rename (Fin.cases 2 (fun _ => 0))

private def copyPin (a : Expr 6) : Twig.Code 6 := Twig.leaf (.bin .and a a)

private def pair (n cells b j a : E) (x : Wire) : Patch where
  conj := false
  len := n
  cells := cells
  base := b
  pos := j
  leaf := Twig.fork .and (copyPin (Patch.lift a)) (copyPin (atOffset x))
    (.var 3) (.var 4) (.var 5)

variable {z i : Nat} {x : Wire} {X : Bus}

private theorem pin_tracks {s : Registers.Bank 6} {src : Bus} {t : Nat} {a : Expr 6}
    (ha : a.eval z s = src t) : Twig.Tracks z s src (.var t) (copyPin a) := by
  apply Twig.Tracks.leaf
  rw [Cursor.view, GateExpr.eval, ha]

private theorem leaves (n cells b j : E) {a : E} {u : Nat} (ha : val z i a = u)
    (hx : BusOK z i x X) :
    (pair n cells b j a x).Leaves z i (wires (val z i n) (fun _ => u) X)
      (val z i n + val z i n) (clause (val z i n)) := by
  intro r hr h base pos _
  let N := val z i n
  change r < N at hr
  let src := wires N (fun _ => u) X
  let s := Patch.frame i 1 r (slots h) base pos
  have l : (Patch.lift a).eval z s = src r := by
    rw [Patch.eval_lift]
    exact ha.trans (ite_eq_left hr).symm
  have right : (atOffset x).eval z s = src (N+r) := by
    unfold src wires
    rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
    refine Eq.trans ?_ (hx r)
    unfold atOffset wireVal
    apply Expr.eval_rename
    intro k
    cases k using Fin.cases <;> rfl
  change (pair n cells b j a x).leaf.eval z s =
    slot src h (Encoding.Circuit.clip (N+N) (clause N r)) base pos
  simp only [clause, Encoding.Circuit.clip, ite_eq_left (show r < N+N by omega),
    ite_eq_left (show N+r < N+N by omega)]
  exact Twig.Tracks.fork (e := .and (.var r) (.var (N+r))) (op := .and) rfl
    (pin_tracks l) (pin_tracks right) (.var 3) (.var 4) (.var 5) (h := h) rfl

/-- Only the tape is indexed in the loop frame. The panel takes a genuine
    one-variable expression, before any new registers are introduced. -/
def query (n cells b j : E) (a : E → E) (x : Wire) : Patch :=
  pair n cells b j (a (row n j)) x

theorem query_matches (n cells b j : E) {a : E → E} {A : Bus}
    (ha : Table z i (PinOK z i) a A) (hx : BusOK z i x X)
    (hc : val z i cells = slots (1 + Series.rounds (val z i n)))
    (hj : val z i j < slots (1 + Series.rounds (val z i n))) :
    (query n cells b j a x).Matches z i
      (slot (wires (val z i n) A X) (1 + Series.rounds (val z i n))
        (Encoding.Circuit.clip (val z i n + val z i n)
          (Encoding.anyTree (val z i n) (clause (val z i n)))) (val z i b) (val z i j)) := by
  have e : val z i (a (row n j)) =
      A (rank (val z i n) (Series.rounds (val z i n)) (val z i j)) :=
    (ha (row n j) : val z i (a (row n j)) = _).trans (congrArg A (eval_row n j z (arg i)))
  refine .tree rfl hc hj (leaves n cells b j e hx) ?_
  have eq := freeze (val z i n) A X (val z i n) 0 _ (val z i b) (val z i j)
    (by omega) (Series.rounds_cover _)
  rw [Nat.zero_add, Fold.get_start, Fold.get_start] at eq
  rw [Nat.add_comm 1]
  exact eq

#print axioms query_matches

end CCV.OutCursor.RoutePatch
