import CCV.RowCursor.Route

namespace CCV.RowCursor
open IndexExpr Registers Replay Sharing MuxCursor TreeCursor Stack

structure Stage (n k : Nat) where
  cap : Expr n
  rule : Rule k
  rest : Flow (n+4)

namespace Stage
variable {n k z r R : Nat} (a : Stage n k)

abbrev width := max (n+k+4) a.rest.dim
def exitPower (r : Nat) := max r (a.rule.bound r)
def power (r : Nat) := max 1 (max r (a.rest.power (a.exitPower r)))

def send (i : Expr k) : Path (n+k+4) (Act (n+k+4) (a.width+1)) := fun c b j =>
  let f := pack (env n k) (i.subst (args n k)) c b j
  .jump (Embed.pad a.width (.lit 0) 0 (Vec.comp a.rest.entry f))

def reset (f : Vec k k) : Vec (n+k+4) k := fun i =>
  let hi := a.cap.subst (env n k)
  let v := (f i).subst (args n k)
  .iteLt hi v hi v

def back (f : Vec k k) : Path (n+k+4) (Act (n+k+4) (a.width+1)) := fun c b j =>
  let s := pack (join (env n k) (a.reset f)) (key (n+k) - 1) c b j
  .jump (Embed.pad a.width (.lit 1) 0 s)

def localAct : Act (n+k+4) (a.width+1) :=
  .cond (key (n+k)) 1 (.done (.lit false))
    (a.rule.route (Branch.act _ _) (args n k) a.send a.back (cells (n+k)) (base (n+k)) (pos (n+k)))

def act : Act (a.width+1) (a.width+1) :=
  .cond 0 (.var 0) (Act.pre (Nat.le_max_left _ _) a.localAct)
    (Act.pre (Nat.le_max_right _ _) (a.rest.act.tag a.width 0))

def active (s : Bank (n+k+4)) := Embed.pad a.width 1 0 s
def child (s : Bank a.rest.dim) := Embed.pad a.width 0 0 s

theorem eval_active (z : Nat) (s : Bank (n+k+4)) :
    a.act.eval z (a.active s) = a.localAct.eval z s := by
  rw [act, active, Act.eval_cond, ite_eq_left (by exact Nat.zero_lt_one), Act.eval_pre]

theorem eval_child (z : Nat) (s : Bank a.rest.dim) :
    a.act.eval z (a.child s) = (a.rest.act.eval z s).map id a.child := by
  rw [act, child, Act.eval_cond, ite_eq_right (by exact Nat.lt_irrefl 0), Act.eval_pre, Act.eval_tag]
  rfl

theorem eval_send (i : Expr k) (x : Bank n) (y : Bank k) (t u v w : Nat)
    (c b j : Expr (n+k+4)) (z : Nat) :
    let s := pack (join x y) t u v w
    (a.send i c b j).eval z s = .inr (a.child (Vec.read a.rest.entry z
      (pack x (i.eval z y) (c.eval z s) (b.eval z s) (j.eval z s)))) := by
  dsimp only
  rw [send, Act.eval_jump, Vec.read_pad, Vec.read_comp, read_pack, read_env, eval_args]
  rfl

theorem eval_reset (f : Vec k k) (x : Bank n) (y : Bank k) (t u v w z : Nat) :
    Vec.read (a.reset f) z (pack (join x y) t u v w) =
      fun i => min (a.cap.eval z x) ((f i).eval z y) := by
  funext i
  unfold Vec.read reset
  rw [Expr.eval, eval_env, eval_args]
  split <;> omega

theorem eval_back (f : Vec k k) (x : Bank n) (y : Bank k) (t u v w : Nat)
    (c b j : Expr (n+k+4)) (z : Nat) :
    let s := pack (join x y) (t+1) u v w
    let y' := fun i => min (a.cap.eval z x) ((f i).eval z y)
    (a.back f c b j).eval z s = .inr (a.active
      (pack (join x y') t (c.eval z s) (b.eval z s) (j.eval z s))) := by
  dsimp only
  rw [back, Act.eval_jump, Vec.read_pad, read_pack, read_join, read_env, eval_reset]
  rfl

theorem enter {s : Bank (n+k+4)} {g : Gate} (hr : a.power r ≤ R) (hs : FitsAt z r s)
    (h : a.localAct.Passes z s a.act R g) : a.act.Runs z R g (a.active s) := by
  unfold power at hr
  have fit : FitsAt z R (a.active s) := hs.pad (Nat.le_refl 1) (by omega) (by omega)
  unfold Act.Passes at h
  cases he : a.localAct.eval z s with
  | inl g' =>
    rw [he] at h
    exact .done fit ((a.eval_active z s).trans (he.trans (congrArg Sum.inl h)))
  | inr s' =>
    rw [he] at h
    exact .more fit ((a.eval_active z s).trans he) h

def Ready (z r : Nat) (x : Bank n) (src : Bus) (cut : Nat) (out : Nat → Words.Expr) :=
  ∀ (i h b j : Nat), i < (z+2)^(a.exitPower r) → slots h < (z+2)^r → b+j < (z+2)^r →
    a.rest.Gives (a.exitPower r) z (pack x i (slots h) b j)
      (slot src h (Encoding.Circuit.clip cut (out i)) b j)

theorem runs {x : Bank n} {src : Bus} {cut : Nat} {out : Nat → Words.Expr}
    (hr : a.power r ≤ R) (hx : FitsAt z r x) (hcap : a.cap.eval z x < (z+2)^r)
    (ready : a.Ready z r x src cut out)
    (t : Nat) (y : Bank k) (h b j : Nat) (ht : t < (z+2)^r) (hy : FitsAt z r y)
    (hc : slots h < (z+2)^r) (hj : b+j < (z+2)^r) :
    a.act.Runs z R (slot src h (Encoding.Circuit.clip cut (a.rule.run z (a.cap.eval z x) out t y)) b j)
      (a.active (pack (join x y) t (slots h) b j)) := by
  induction t generalizing y h b j with
  | zero =>
    apply a.enter hr (fits_pack (fits_join hx hy) ht hc hj)
    rw [Rule.run, Encoding.Circuit.clip, slot, Act.Passes, localAct, Act.eval_cond,
      ite_eq_left (by exact Nat.zero_lt_one), Act.eval_done]
    simp [padGate, GateExpr.eval]
  | succ t ih =>
    apply a.enter hr (fits_pack (fits_join hx hy) ht hc hj)
    let s := pack (join x y) (t+1) (slots h) b j
    let next := a.rule.run z (a.cap.eval z x) out t
    let ok := fun (c : Act (n+k+4) (a.width+1)) g => c.Passes z s a.act R g
    have ho (i : Expr k) (hi : i.degree r ≤ a.rule.bound r) :
        Path.Tracks z s src cut ((z+2)^r) ok (out (i.eval z y)) (a.send i) := by
      intro c l p m eq hm hp
      unfold ok Act.Passes s
      rw [eval_send]
      change a.act.Runs _ _ _ (a.child _)
      have hi' := hy.expr i (Nat.le_trans hi (Nat.le_max_right r _))
      have hr' := hr
      unfold power at hr'
      apply Act.Runs.pad (a.eval_child z) (Nat.zero_le 1) (show 1 ≤ R by omega)
      rw [eq]
      exact ready _ _ _ _ hi' hm hp R (by omega)
    have hg (f : Vec k k) : Path.Tracks z s src cut ((z+2)^r) ok
        (next (fun i => min (a.cap.eval z x) ((f i).eval z y))) (a.back f) := by
      intro c l p m eq hm hp
      unfold ok Act.Passes s
      rw [eval_back]
      change a.act.Runs _ _ _ (a.active _)
      rw [eq]
      exact ih _ _ _ _ (by omega) (fun _ => Nat.lt_of_le_of_lt (Nat.min_le_left ..) hcap) hm hp
    have law := a.rule.tracks (Branch.act_sound z s a.act R) (args n k)
      (read_args x y (t+1) (slots h) b j) (a.cap.eval z x) a.send a.back out next ho hg
    rw [Rule.run, Act.Passes, localAct, Act.eval_cond,
      ite_eq_right (show ¬ (key (n+k)).eval z s < (1 : Expr (n+k+4)).eval z s by
        change ¬ t+1 < 1; omega)]
    exact law (cells _) (base _) (pos _) h rfl hc hj

#print axioms runs
end Stage
end CCV.RowCursor
