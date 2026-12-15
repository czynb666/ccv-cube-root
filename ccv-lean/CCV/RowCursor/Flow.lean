import CCV.MuxCursor.Select

namespace CCV.RowCursor
open IndexExpr Registers Replay MuxCursor TreeCursor

abbrev Vec (v d : Nat) := Fin d → Expr v

namespace Vec
variable {u v d : Nat}

def read (f : Vec v d) (z : Nat) (x : Bank v) : Bank d := fun i => (f i).eval z x
def vars (v : Nat) : Vec v v := Expr.var
def comp (g : Vec v d) (f : Vec u v) : Vec u d := fun i => (g i).subst f

theorem read_comp (g : Vec v d) (f : Vec u v) (z : Nat) (x : Bank u) :
    read (comp g f) z x = read g z (read f z x) := funext fun i => (g i).eval_subst f z x

theorem read_pad (u t : Nat) (f : Vec v d) (z : Nat) (x : Bank v) :
    read (Embed.pad u (.lit t) 0 f) z x = Embed.pad u t 0 (read f z x) := by
  funext j
  cases j using Fin.cases with
  | zero => rfl
  | succ j =>
    change (if h : j.val < d then f ⟨j.val,h⟩ else 0).eval z x =
      (if h : j.val < d then (f ⟨j.val,h⟩).eval z x else 0)
    split <;> rfl

theorem read_cond (e f : Expr v) (p q : Vec v d) (z : Nat) (x : Bank v) :
    read (fun j => e.iteLt f (p j) (q j)) z x =
    if e.eval z x < f.eval z x then read p z x else read q z x := by
  split <;> funext j <;> unfold read <;> rw [Expr.eval] <;> split <;> first | rfl | contradiction

def degree (f : Vec v d) (r : Nat) := (List.ofFn fun i => (f i).degree r).foldr max 0

theorem degree_le (f : Vec v d) (r : Nat) (i : Fin d) : (f i).degree r ≤ degree f r := by
  induction d with
  | zero => exact i.elim0
  | succ d ih =>
    rw [degree, List.ofFn_succ, List.foldr_cons]
    cases i using Fin.cases with
    | zero => exact Nat.le_max_left ..
    | succ j => exact Nat.le_trans (ih (fun j => f j.succ) j) (Nat.le_max_right ..)

end Vec

def FitsAt {d : Nat} (z r : Nat) (x : Bank d) := ∀ i, x i < (z+2)^r

variable {u v d z r R : Nat}

theorem FitsAt.mono {x : Bank d} (h : FitsAt z r x) (hr : r ≤ R) : FitsAt z R x :=
  fun i => Nat.lt_of_lt_of_le (h i) (Nat.pow_le_pow_right (by omega) hr)

theorem FitsAt.expr {x : Bank v} (h : FitsAt z r x) (e : Expr v) (hr : e.degree r ≤ R) :
    e.eval z x < (z+2)^R := (e.small_of_bound _ _ _ h (Nat.pow_le_pow_right (by omega) hr)).lt

theorem FitsAt.read {x : Bank v} (h : FitsAt z r x) (f : Vec v d) (hr : Vec.degree f r ≤ R) :
    FitsAt z R (Vec.read f z x) := fun i => h.expr _ (Nat.le_trans (Vec.degree_le f _ i) hr)

theorem FitsAt.pad {x : Bank d} (h : FitsAt z r x) {t : Nat} (ht : t ≤ 1) (hr : 1 ≤ R)
    (le : r ≤ R) : FitsAt z R (Embed.pad v t 0 x) :=
  Embed.small (Nat.lt_of_lt_of_le (show t < (z+2)^1 by rw [Nat.pow_one]; omega)
    (Nat.pow_le_pow_right (by omega) hr)) (h.mono le)

/-- A finite synchronous instruction, possibly ending the query. -/
structure Act (v d : Nat) where
  test : Expr v
  move : Vec v d
  emit : GateExpr v

namespace Act

def eval (a : Act v d) (z : Nat) (x : Bank v) : Gate ⊕ Bank d :=
  if a.test.eval z x = 0 then .inl (a.emit.eval z x) else .inr (Vec.read a.move z x)

def done (g : GateExpr v) : Act v d := ⟨0, fun _ => 0, g⟩
def jump (f : Vec v d) : Act v d := ⟨1, f, .lit false⟩
def cond (a b : Expr v) (l h : Act v d) : Act v d :=
  ⟨.iteLt a b l.test h.test, fun j => .iteLt a b (l.move j) (h.move j), .branch a b l.emit h.emit⟩

theorem eval_done (g : GateExpr v) (z : Nat) (x : Bank v) :
    (done g : Act v d).eval z x = .inl (g.eval z x) := rfl
theorem eval_jump (f : Vec v d) (z : Nat) (x : Bank v) :
    (jump f).eval z x = .inr (Vec.read f z x) := rfl
theorem eval_cond (a b : Expr v) (l h : Act v d) (z : Nat) (x : Bank v) :
    (cond a b l h).eval z x = if a.eval z x < b.eval z x then l.eval z x else h.eval z x := by
  by_cases e : a.eval z x < b.eval z x <;>
    simp only [eval, cond, Expr.eval, GateExpr.eval, Vec.read_cond, e, ite_true, ite_false]

def pre (h : v ≤ u) (a : Act v d) : Act (u+1) d :=
  ⟨a.test.rename (Embed.reg h), fun j => (a.move j).rename (Embed.reg h), Embed.gate h a.emit⟩

theorem eval_pre (h : v ≤ u) (a : Act v d) (z t : Nat) (x : Bank v) :
    (pre h a).eval z (Embed.pad u t 0 x) = a.eval z x := by
  have e (f : Expr v) := f.eval_rename (Embed.reg h) z x _ (Embed.at_reg h t x)
  unfold eval Vec.read
  simp only [pre, e, Embed.eval_gate]

def tag (u t : Nat) (a : Act v d) : Act v (u+1) :=
  ⟨a.test, Embed.pad u (.lit t) 0 a.move, a.emit⟩

theorem eval_tag (u t : Nat) (a : Act v d) (z : Nat) (x : Bank v) :
    (tag u t a).eval z x = (a.eval z x).map id (Embed.pad u t 0) := by
  unfold eval tag
  dsimp only
  rw [Vec.read_pad]
  split <;> rfl

inductive Runs (a : Act d d) (z r : Nat) (g : Gate) : Bank d → Prop where
  | done {x} (h : FitsAt z r x) (e : a.eval z x = .inl g) : Runs a z r g x
  | more {x y} (h : FitsAt z r x) (e : a.eval z x = .inr y) (rest : Runs a z r g y) : Runs a z r g x

variable {a : Act d d} {x : Bank d} {g : Gate}

theorem Runs.pad {b : Act (u+1) (u+1)} {t : Nat}
    (link : ∀ y, b.eval z (Embed.pad u t 0 y) = (a.eval z y).map id (Embed.pad u t 0))
    (ht : t ≤ 1) (hr : 1 ≤ r) (h : a.Runs z r g x) : b.Runs z r g (Embed.pad u t 0 x) := by
  induction h with
  | done fit e => exact .done (fit.pad ht hr (Nat.le_refl _)) (by rw [link, e]; rfl)
  | more fit e _ ih => exact .more (fit.pad ht hr (Nat.le_refl _)) (by rw [link, e]; rfl) ih

def loop (key : Fin d) (load : Vec d d) (a : Act d d) : Loop d :=
  ⟨key, load, a.test, a.move, a.emit⟩

theorem Runs.returns (key : Fin d) (load : Vec d d) (h : a.Runs z r g x) :
    (a.loop key load).Returns r z g x := by
  induction h with
  | done fit e =>
    unfold eval at e
    split at e
    · exact .done fit ‹_› (Sum.inl.inj e)
    · contradiction
  | more fit e _ ih =>
    unfold eval at e
    split at e
    · contradiction
    · refine .more fit (Nat.pos_of_ne_zero ‹_›) ?_
      rw [← Sum.inr.inj e] at ih
      exact ih

end Act

/-- A local program with a vector of entry arguments. `power r` is inferred
    by the constructors below, separately from arithmetic scratch space. -/
structure Flow (v : Nat) where
  dim : Nat
  entry : Vec v dim
  act : Act dim dim
  power : Nat → Nat

namespace Flow

def Gives (p : Flow v) (r z : Nat) (x : Bank v) (g : Gate) :=
  ∀ R, p.power r ≤ R → p.act.Runs z R g (Vec.read p.entry z x)

def halt (g : GateExpr v) : Flow v := ⟨v, Vec.vars v, .done g, id⟩

theorem gives_halt (g : GateExpr v) {x : Bank v} (h : FitsAt z r x) :
    (halt g).Gives r z x (g.eval z x) := fun _ hr => .done (h.mono hr) rfl

def choose (e f : Expr v) (p q : Flow v) : Flow v :=
  let w := max p.dim q.dim
  let pe := Embed.pad w (.lit 1) 0 p.entry
  let qe := Embed.pad w (.lit 0) 0 q.entry
  let pa := Act.pre (Nat.le_max_left p.dim q.dim) (p.act.tag w 1)
  let qa := Act.pre (Nat.le_max_right p.dim q.dim) (q.act.tag w 0)
  ⟨w+1, fun j => .iteLt e f (pe j) (qe j), .cond 0 (.var 0) pa qa,
    fun r => max 1 (max (p.power r) (q.power r))⟩

theorem gives_choose {e f : Expr v} {p q : Flow v} {x : Bank v} {g : Gate}
    (h : if e.eval z x < f.eval z x then p.Gives r z x g else q.Gives r z x g) :
    (choose e f p q).Gives r z x g := by
  intro R hr
  change max 1 (max (p.power r) (q.power r)) ≤ R at hr
  split at h
  · rename_i he
    simp only [choose, Vec.read_cond, ite_eq_left he, Vec.read_pad]
    refine Act.Runs.pad ?_ (Nat.le_refl 1) (by omega) (h R (by omega))
    intro y
    rw [Act.eval_cond, ite_eq_left (by exact Nat.zero_lt_one), Act.eval_pre, Act.eval_tag]
  · rename_i he
    simp only [choose, Vec.read_cond, ite_eq_right he, Vec.read_pad]
    refine Act.Runs.pad ?_ (Nat.zero_le 1) (by omega) (h R (by omega))
    intro y
    rw [Act.eval_cond, ite_eq_right (by exact Nat.lt_irrefl 0), Act.eval_pre, Act.eval_tag]

#print axioms gives_choose
#print axioms Act.Runs.returns

end Flow
end CCV.RowCursor
