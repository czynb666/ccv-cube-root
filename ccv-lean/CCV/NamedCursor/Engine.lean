import CCV.NamedCursor.Layout
import CCV.TreeCursor.TwigCore

namespace CCV.NamedCursor.Engine
open Replay Registers IndexExpr Sharing TreeCursor

abbrev E := Expr 11
abbrev X := Bank 11

/-- A tail call carries a tag, a specialization, two operands and four
    local coordinates. The remaining three registers locate the subtree. -/
structure Args (α : Type) where
  tag : α
  kind : α
  a : α
  b : α
  u : α
  v : α
  w : α
  t : α

def frame {α : Type} (a : Args α) (c b j : α) (k : Fin 11) : α :=
  match k.val with
  | 0 => a.tag | 1 => a.kind | 2 => a.a | 3 => a.b | 4 => a.u | 5 => a.v
  | 6 => a.w | 7 => a.t | 8 => c | 9 => b | _ => j

def fields : Args E := ⟨.var 0,.var 1,.var 2,.var 3,.var 4,.var 5,.var 6,.var 7⟩

def eval (z : Nat) (x : X) (a : Args E) : Args Nat :=
  ⟨a.tag.eval z x,a.kind.eval z x,a.a.eval z x,a.b.eval z x,
    a.u.eval z x,a.v.eval z x,a.w.eval z x,a.t.eval z x⟩

theorem eval_frame (z : Nat) (x : X) (a : Args E) (c b j : E) :
    (fun k => (frame a c b j k).eval z x) = frame (eval z x a) (c.eval z x) (b.eval z x) (j.eval z x) := by
  funext k; unfold frame; split <;> rfl

structure Act where
  go : E
  step : Fin 11 → E
  out : GateExpr 11

def done (g : GateExpr 11) : Act := ⟨0, fun _ => 0, g⟩
def cond (s t : E) (l r : Act) : Act :=
  ⟨.iteLt s t l.go r.go, fun k => .iteLt s t (l.step k) (r.step k), .branch s t l.out r.out⟩

abbrev Wire := E → E → E → Act
def jump (a : Args E) : Wire := fun c b j => ⟨1, frame a c b j, .lit false⟩
def endAt (u : Twig.Code 11) : Wire := fun c b j => done (u c b j)
def lit (v : Bool) := endAt (Twig.leaf (.lit v))
def read (cut i : E) := endAt (Twig.clipped cut i i)
def branch (s t : E) (l r : Wire) : Wire := fun c b j => cond s t (l c b j) (r c b j)
def fork (op : Op) (l r : Wire) : Wire := fun c b j =>
  let k := c/2
  cond c 2 (done (.lit false)) <| cond j k (l k b j) <|
    cond j (k+k) (r k (b+k) (j-k)) (done (.bin op (b+(k-1)) (b+k+(k-1))))
def neg (l : Wire) := fork .nand l l

structure VM where
  machine : Loop 11
  r : Nat
  z : Nat
  cut : Nat

namespace VM
variable (A : VM)

def cap := (A.z+2)^A.r
def result (x : X) (s : Act) (g : Gate) : Prop :=
  if s.go.eval A.z x = 0 then s.out.eval A.z x = g
  else A.machine.Returns A.r A.z g (fun i => (s.step i).eval A.z x)

def Tracks (x : X) (e : Words.Expr) (u : Wire) : Prop :=
  ∀ c b j : E, ∀ h, c.eval A.z x = slots h → b.eval A.z x + slots h < A.cap →
    j.eval A.z x < slots h → A.result x (u c b j)
      (slot id h (Encoding.Circuit.clip A.cut e) (b.eval A.z x) (j.eval A.z x))

def Calls (a : Args Nat) (e : Words.Expr) : Prop :=
  ∀ h b j, b + slots h < A.cap → j < slots h → A.machine.Returns A.r A.z
    (slot id h (Encoding.Circuit.clip A.cut e) b j) (frame a (slots h) b j)

variable {A} {x : X} {s t : E} {L R e : Words.Expr} {l r u : Wire}

theorem result_cond {p q : Act} {g : Gate} : A.result x (cond s t p q) g ↔
    if s.eval A.z x < t.eval A.z x then A.result x p g else A.result x q g := by
  by_cases h : s.eval A.z x < t.eval A.z x <;>
    simp only [result, cond, Expr.eval, GateExpr.eval, h, ite_true, ite_false]

theorem Tracks.left (h : s.eval A.z x < t.eval A.z x) (hl : A.Tracks x e l) :
    A.Tracks x e (branch s t l r) := by
  intro c b j k hc hb hj
  rw [branch, result_cond, ite_eq_left h]
  exact hl c b j k hc hb hj

theorem Tracks.right (h : ¬ s.eval A.z x < t.eval A.z x) (hr : A.Tracks x e r) :
    A.Tracks x e (branch s t l r) := by
  intro c b j k hc hb hj
  rw [branch, result_cond, ite_eq_right h]
  exact hr c b j k hc hb hj

theorem Tracks.leaf {v : Twig.Code 11}
    (h : Twig.Tracks A.z x id (Encoding.Circuit.clip A.cut e) v) : A.Tracks x e (endAt v) := by
  intro c b j k hc _ _
  exact h c b j hc

theorem Tracks.lit (v : Bool) : A.Tracks x (.lit v) (lit v) := Tracks.leaf (Twig.Tracks.leaf rfl)

theorem Tracks.var (cut i : E) (hc : cut.eval A.z x = A.cut) :
    A.Tracks x (.var (i.eval A.z x)) (read cut i) := by
  apply Tracks.leaf
  rw [← hc]; exact Twig.tracks_clipped cut i i rfl

theorem Tracks.jump {a : Args E} (h : A.Calls (eval A.z x a) e) :
    A.Tracks x e (jump a) := by
  intro c b j k hc hb hj
  change A.machine.Returns _ _ _ (fun i => (frame a c b j i).eval A.z x)
  rw [eval_frame, hc]
  exact h k _ _ hb hj

theorem Tracks.fork {op : Op}
    (he : Cursor.view id (Encoding.Circuit.clip A.cut e) =
      .fork op (Encoding.Circuit.clip A.cut L) (Encoding.Circuit.clip A.cut R))
    (hl : A.Tracks x L l) (hr : A.Tracks x R r) : A.Tracks x e (fork op l r) := by
  intro c b j h hc hb hj
  rw [← Cursor.walk_slot, Engine.fork, result_cond]
  cases h with
  | zero =>
    rw [ite_eq_left (by rw [hc]; exact Nat.lt_succ_self 1), Cursor.walk, he]; rfl
  | succ h =>
    have hs := slots_step h
    have pos := slots_pos h
    have half : (c/2).eval A.z x = slots h := by change c.eval A.z x/2 = _; omega
    have twice : (c/2+c/2).eval A.z x = slots h + slots h := congrArg (fun a => a+a) half
    rw [ite_eq_right (by change ¬ c.eval A.z x < 2; omega), result_cond, half, Cursor.walk, he]
    dsimp only
    by_cases left : j.eval A.z x < slots h
    · rw [ite_eq_left left, ite_eq_left left, Cursor.walk_slot]
      exact hl _ _ _ _ half (by omega) left
    rw [ite_eq_right left, ite_eq_right left, result_cond, twice]
    by_cases right : j.eval A.z x < slots h + slots h
    · have be : (b+c/2).eval A.z x = b.eval A.z x + slots h := congrArg (b.eval A.z x + ·) half
      have je : (j-c/2).eval A.z x = j.eval A.z x - slots h := congrArg (j.eval A.z x - ·) half
      rw [ite_eq_left right, ite_eq_left right, Cursor.walk_slot, ← be, ← je]
      exact hr _ _ _ _ half (by rw [be]; omega) (by rw [je]; omega)
    rw [ite_eq_right right, ite_eq_right right]
    change Gate.bin op (b.eval A.z x + ((c/2).eval A.z x - 1))
      (b.eval A.z x + (c/2).eval A.z x + ((c/2).eval A.z x - 1)) = _
    rw [half]; rfl

theorem Tracks.and (hl : A.Tracks x L l) (hr : A.Tracks x R r) :
    A.Tracks x (.and L R) (Engine.fork .and l r) := Tracks.fork rfl hl hr
theorem Tracks.or (hl : A.Tracks x L l) (hr : A.Tracks x R r) :
    A.Tracks x (.or L R) (Engine.fork .or l r) := Tracks.fork rfl hl hr
theorem Tracks.xor (hl : A.Tracks x L l) (hr : A.Tracks x R r) :
    A.Tracks x (.xor L R) (Engine.fork .xor l r) := Tracks.fork rfl hl hr
theorem Tracks.neg (hl : A.Tracks x L l) : A.Tracks x (.not L) (neg l) := Tracks.fork rfl hl hl

#print axioms Tracks.jump
#print axioms Tracks.fork

end VM
end CCV.NamedCursor.Engine
