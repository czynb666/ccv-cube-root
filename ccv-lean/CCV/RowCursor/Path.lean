import CCV.RowCursor.Flow
import CCV.RowCursor.Term

namespace CCV.RowCursor
open IndexExpr Registers Replay Sharing TreeCursor

variable {v d z r B cut : Nat} {α : Type} {x : Bank v} {src : Bus}

/-- The same finite fragment can either start a program or form the body
    of a recursive stage. Only the latter has back edges. -/
structure Branch (v : Nat) (α : Type) where
  halt : GateExpr v → α
  pick : Expr v → Expr v → α → α → α

structure Branch.Sound (a : Branch v α) (z : Nat) (x : Bank v) (ok : α → Gate → Prop) : Prop where
  halt : ∀ e, ok (a.halt e) (e.eval z x)
  pick : ∀ {u w l h g}, (if u.eval z x < w.eval z x then ok l g else ok h g) →
    ok (a.pick u w l h) g

def Branch.flow (v : Nat) : Branch v (Flow v) := ⟨Flow.halt, Flow.choose⟩
def Branch.act (v d : Nat) : Branch v (Act v d) := ⟨Act.done, Act.cond⟩

theorem Branch.flow_sound (hx : FitsAt z r x) :
    (flow v).Sound z x (fun p g => p.Gives r z x g) :=
  ⟨fun e => Flow.gives_halt e hx, fun h => Flow.gives_choose h⟩

def Act.Passes (a : Act v d) (z : Nat) (x : Bank v) (b : Act d d) (r : Nat) (g : Gate) :=
  (a.eval z x).elim (· = g) (b.Runs z r g)

theorem Branch.act_sound (z : Nat) (x : Bank v) (b : Act d d) (r : Nat) :
    (act v d).Sound z x (fun a g => a.Passes z x b r g) := by
  refine ⟨fun _ => rfl, ?_⟩
  intro u w l h g hh
  change (Act.cond u w l h).Passes _ _ _ _ _
  unfold Act.Passes
  rw [Act.eval_cond]
  split at hh <;> first | rw [ite_eq_left ‹_›]; exact hh | rw [ite_eq_right ‹_›]; exact hh

abbrev Path (v : Nat) (α : Type) := Expr v → Expr v → Expr v → α

namespace Path

def fork (a : Branch v α) (op : Op) (l h : Path v α) : Path v α := fun cells b j =>
  let k := cells / 2
  a.pick cells 2 (a.halt (.lit false)) <|
    a.pick j k (l k b j) <|
      a.pick j (k+k) (h k (b+k) (j-k)) (a.halt (.bin op (b+(k-1)) (b+k+(k-1))))

def pick (a : Branch v α) (u w : Expr v) (l h : Path v α) : Path v α := fun cells b j =>
  a.pick u w (l cells b j) (h cells b j)

def leaf (a : Branch v α) (e : Twig.Code v) : Path v α := fun cells b j => a.halt (e cells b j)

def Tracks (z : Nat) (x : Bank v) (src : Bus) (cut B : Nat) (ok : α → Gate → Prop)
    (e : Words.Expr) (p : Path v α) : Prop :=
  ∀ (cells b j : Expr v) (h : Nat), cells.eval z x = slots h → slots h < B →
    b.eval z x + j.eval z x < B → ok (p cells b j)
      (slot src h (Encoding.Circuit.clip cut e) (b.eval z x) (j.eval z x))

variable {a : Branch v α} {ok : α → Gate → Prop} {p q : Path v α}
  {l u e : Words.Expr} {op : Op}

theorem Tracks.leaf (ha : a.Sound z x ok) {f : Twig.Code v}
    (hf : Twig.Tracks z x src (Encoding.Circuit.clip cut e) f) :
    Tracks z x src cut B ok e (leaf a f) := by
  intro cells b j h hc _ _
  rw [← hf cells b j hc]
  exact ha.halt _

theorem Tracks.lit (ha : a.Sound z x ok) (c : Bool) :
    Tracks z x src cut B ok (.lit c) (Path.leaf a (Twig.leaf (.lit c))) :=
  Tracks.leaf ha (Twig.Tracks.leaf rfl)

theorem Tracks.pick (ha : a.Sound z x ok) (i j : Expr v)
    (hl : Tracks z x src cut B ok l p) (hr : Tracks z x src cut B ok u q) :
    Tracks z x src cut B ok (if i.eval z x < j.eval z x then l else u) (pick a i j p q) := by
  intro cells b k h hc hs hb
  apply ha.pick
  split
  · exact hl _ _ _ _ hc hs hb
  · exact hr _ _ _ _ hc hs hb

theorem Tracks.fork (ha : a.Sound z x ok)
    (he : Cursor.view src (Encoding.Circuit.clip cut e) = .fork op
      (Encoding.Circuit.clip cut l) (Encoding.Circuit.clip cut u))
    (hl : Tracks z x src cut B ok l p) (hr : Tracks z x src cut B ok u q) :
    Tracks z x src cut B ok e (fork a op p q) := by
  intro cells b j h hc hs hb
  rw [← Cursor.walk_slot]
  unfold Path.fork
  apply ha.pick
  cases h with
  | zero =>
    rw [Cursor.walk, he, ite_eq_left (by rw [hc]; exact Nat.lt_succ_self 1)]
    exact ha.halt (.lit false)
  | succ h =>
    let k := cells / 2
    rw [slots_step] at hs
    have hk : k.eval z x = slots h := by
      change cells.eval z x / 2 = slots h
      rw [hc, slots_step]
      omega
    have big : ¬cells.eval z x < 2 := by
      rw [hc, slots_step]
      have := slots_pos h
      omega
    simp only [Cursor.walk, he, ite_eq_right (show ¬ cells.eval z x < (2 : Expr v).eval z x from big)]
    apply ha.pick
    rw [show (cells / 2).eval z x = slots h from hk]
    split
    · rw [Cursor.walk_slot]
      exact hl k b j h hk (by omega) hb
    · rename_i nj
      apply ha.pick
      rw [show (cells / 2 + cells / 2).eval z x = slots h + slots h from congr (congrArg Nat.add hk) hk]
      split
      · have eb : (b+k).eval z x = b.eval z x + slots h := congrArg (b.eval z x + ·) hk
        have ej : (j-k).eval z x = j.eval z x - slots h := congrArg (j.eval z x - ·) hk
        rw [Cursor.walk_slot, ← eb, ← ej]
        exact hr k (b+k) (j-k) h hk (by omega) (by rw [eb, ej]; omega)
      · have hh := ha.halt (.bin op (b+(k-1)) (b+k+(k-1)))
        change ok _ (.bin op (b.eval z x + (k.eval z x - 1))
          (b.eval z x + k.eval z x + (k.eval z x - 1))) at hh
        rw [hk] at hh
        exact hh

#print axioms Tracks.fork

end Path
end CCV.RowCursor
