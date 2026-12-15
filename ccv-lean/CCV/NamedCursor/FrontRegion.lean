import CCV.TreeCursor.TwigCore

namespace CCV.NamedCursor.Front
open Registers Replay Sharing IndexExpr TreeCursor
open Encoding.Circuit (clip)

/-- A physical subset of a padded postorder block. A fork includes its root. -/
inductive Region where
  | hole
  | all
  | fork (l r : Region)

namespace Region

def Contains : Region → Nat → Nat → Prop
  | .hole, _, _ => False
  | .all, _, _ => True
  | .fork l r, c, j =>
    let k := c/2
    if j < k then l.Contains k j else if j < k+k then r.Contains k (j-k) else True

def head := fork hole hole

theorem root {a : Region} (ha : a ≠ hole) (h : Nat) :
    a.Contains (slots h) (slots h - 1) := by
  cases a with
  | hole => contradiction
  | all => trivial
  | fork =>
    cases h with
    | zero => exact True.intro
    | succ h =>
      rw [Contains, slots_step]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      trivial

end Region

/-- Only these index expressions and gate expressions are compiled. -/
structure Piece (v : Nat) where
  owns : Expr v → Expr v → Expr v
  run : Twig.Code v

namespace Piece
variable {v : Nat}

def hole : Piece v := ⟨fun _ _ => 0, fun _ _ _ => .lit false⟩
def full (g : Twig.Code v) : Piece v := ⟨fun _ _ => 1, g⟩
def lit (b : Bool) : Piece v := full (Twig.leaf (.lit b))
def copy (cut i : Expr v) : Piece v := full (Twig.clipped cut i i)

def fork (op : Op) (l r : Piece v) : Piece v where
  owns c j :=
    let k := c/2
    .iteLt j k (l.owns k j) (.iteLt j (k+k) (r.owns k (j-k)) 1)
  run := Twig.fork op l.run r.run

def branch (a b : Expr v) (l r : Piece v) : Piece v where
  owns c j := .iteLt a b (l.owns c j) (r.owns c j)
  run c base j := .branch a b (l.run c base j) (r.run c base j)

def neg (l : Piece v) := fork .nand l l

variable {z : Nat} {x : Bank v} {cut : Nat} {a b : Expr v} {p q : Piece v}
  {A B : Region} {e L R : Words.Expr} {op : Op}

structure Tracks (z : Nat) (x : Bank v) (cut : Nat) (e : Words.Expr) (a : Region) (p : Piece v) : Prop where
  domain : ∀ c j, 0 < (p.owns c j).eval z x ↔ a.Contains (c.eval z x) (j.eval z x)
  gate : ∀ c base j {h}, c.eval z x = slots h → a.Contains (slots h) (j.eval z x) →
    (p.run c base j).eval z x = slot id h (clip cut e) (base.eval z x) (j.eval z x)

theorem Tracks.hole : Tracks z x cut e .hole hole :=
  ⟨fun _ _ => iff_of_false (Nat.lt_irrefl 0) id, fun _ _ _ _ _ h => False.elim h⟩

theorem Tracks.full {g : Twig.Code v} (h : Twig.Tracks z x id (clip cut e) g) :
    Tracks z x cut e .all (full g) :=
  ⟨fun _ _ => iff_of_true Nat.zero_lt_one True.intro, fun c base j _ hc _ => h c base j hc⟩

theorem Tracks.lit (b : Bool) : Tracks z x cut (.lit b) .all (lit b) :=
  Tracks.full (Twig.Tracks.leaf rfl)

theorem Tracks.copy (i : Expr v) : Tracks z x (a.eval z x) (.var (i.eval z x)) .all (copy a i) :=
  Tracks.full (Twig.tracks_clipped _ _ _ rfl)

theorem Tracks.left (h : a.eval z x < b.eval z x) (hp : Tracks z x cut e A p) :
    Tracks z x cut e A (branch a b p q) := by
  constructor
  · intro c j
    rw [branch, Expr.eval, ite_eq_left h, hp.domain]
  · intro c base j t hc hj
    rw [branch, GateExpr.eval, ite_eq_left h, hp.gate c base j hc hj]

theorem Tracks.right (h : ¬ a.eval z x < b.eval z x) (hq : Tracks z x cut e A q) :
    Tracks z x cut e A (branch a b p q) := by
  constructor
  · intro c j
    rw [branch, Expr.eval, ite_eq_right h, hq.domain]
  · intro c base j t hc hj
    rw [branch, GateExpr.eval, ite_eq_right h, hq.gate c base j hc hj]

theorem Tracks.fork (he : Cursor.view id (clip cut e) = .fork op (clip cut L) (clip cut R))
    (hl : Tracks z x cut L A p) (hr : Tracks z x cut R B q) :
    Tracks z x cut e (.fork A B) (fork op p q) := by
  constructor
  · intro c j
    let k := c/2
    change 0 < (if j.eval z x < k.eval z x then (p.owns k j).eval z x else
      if j.eval z x < k.eval z x + k.eval z x then (q.owns k (j-k)).eval z x else 1) ↔ _
    rw [Region.Contains]
    by_cases h : j.eval z x < k.eval z x
    · rw [ite_eq_left h, hl.domain]
      exact (ite_eq_left h).symm.to_iff
    rw [ite_eq_right h, ite_eq_right (show ¬ j.eval z x < c.eval z x / 2 from h)]
    by_cases t : j.eval z x < k.eval z x + k.eval z x
    · rw [ite_eq_left t, hr.domain, ite_eq_left (show j.eval z x < c.eval z x/2+c.eval z x/2 from t)]
      rfl
    rw [ite_eq_right t, ite_eq_right (show ¬ j.eval z x < c.eval z x/2+c.eval z x/2 from t)]
    exact iff_of_true Nat.zero_lt_one True.intro
  intro c base j h hc hj
  rw [← Cursor.walk_slot]
  cases h with
  | zero =>
    change (Twig.fork op p.run q.run c base j).eval z x = _
    rw [Cursor.walk, he, Twig.fork, GateExpr.eval, ite_eq_left (by rw [hc]; exact Nat.lt_succ_self 1)]
    rfl
  | succ h =>
    let k := c/2
    have hk : k.eval z x = slots h := by
      change c.eval z x / 2 = slots h
      rw [hc, slots_step]
      omega
    have half : slots (h+1)/2 = slots h := by rw [slots_step]; omega
    have big : ¬ c.eval z x < 2 := by rw [hc, slots_step]; have := slots_pos h; omega
    rw [Region.Contains, half] at hj
    rw [Cursor.walk, he]
    change (if c.eval z x < 2 then Gate.lit false else
      if j.eval z x < k.eval z x then (p.run k base j).eval z x else
      if j.eval z x < k.eval z x + k.eval z x then (q.run k (base+k) (j-k)).eval z x else
      Gate.bin op (base.eval z x + (k.eval z x - 1))
        (base.eval z x + k.eval z x + (k.eval z x - 1))) = _
    rw [ite_eq_right big, hk]
    by_cases left : j.eval z x < slots h
    · rw [ite_eq_left left] at hj
      simp only [ite_eq_left left, hl.gate k base j hk hj, Cursor.walk_slot]
    by_cases right : j.eval z x < slots h + slots h
    · rw [ite_eq_right left, ite_eq_left right] at hj
      have eb : (base+k).eval z x = base.eval z x + slots h := congrArg (base.eval z x + ·) hk
      have ej : (j-k).eval z x = j.eval z x - slots h := congrArg (j.eval z x - ·) hk
      simp only [ite_eq_right left, ite_eq_left right, hr.gate k (base+k) (j-k) hk (by rwa [ej]),
        eb, ej, Cursor.walk_slot]
    simp only [ite_eq_right left, ite_eq_right right, root]

theorem Tracks.and (hl : Tracks z x cut L A p) (hr : Tracks z x cut R B q) :
    Tracks z x cut (.and L R) (.fork A B) (Piece.fork .and p q) := Tracks.fork rfl hl hr

theorem Tracks.or (hl : Tracks z x cut L A p) (hr : Tracks z x cut R B q) :
    Tracks z x cut (.or L R) (.fork A B) (Piece.fork .or p q) := Tracks.fork rfl hl hr

theorem Tracks.neg (hl : Tracks z x cut L A p) :
    Tracks z x cut (.not L) (.fork A A) (neg p) := Tracks.fork rfl hl hl

#print axioms Tracks.fork

end Piece
end CCV.NamedCursor.Front
