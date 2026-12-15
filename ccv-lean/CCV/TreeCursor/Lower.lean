import CCV.TreeCursor.Loop
import CCV.TreeCursor.Sim

namespace CCV.TreeCursor.Loop
open Registers Replay IndexExpr

variable {v : Nat} (a : Loop v)

def regs := max (max (Sim.room a.load) (Sim.room a.step)) (v + max a.test.extra a.emit.extra + 1)

def degree (r : Nat) := max (max 1 r) (max (max (Sim.degree a.load r) (Sim.degree a.step r))
  (max (a.test.degree r) (a.emit.degree r)))

theorem fits : v ≤ a.regs := by unfold regs; omega

def tmp : Fin a.regs := ⟨v, by unfold regs; omega⟩
def src : Fin a.regs := Fin.castLE a.fits a.key

def probe : Stmt a.regs := a.test.code (Fin.castLE a.fits) a.tmp
def body : Stmt a.regs := .seq (Sim.code a.step a.fits) a.probe

def seek : Query a.regs := .pre (.loop .zero (.reg a.tmp) a.body)
  (a.emit.code (Fin.castLE a.fits) a.tmp)

def query : Query a.regs := .pre (Sim.code a.load a.fits) (.pre a.probe a.seek)
def gen : Gen := a.query.gen a.src

variable {a} {n r k i : Nat} {x : Bank v} {g : Gate} {s : Bank a.regs}

private theorem placed (hs : ∀ j, s (Fin.castLE a.fits j) = x j) :
    Placed (Fin.castLE a.fits) x s a.tmp := fun j => ⟨j.isLt, hs j⟩

private theorem probe_runs (hk : a.degree r ≤ k) (hx : ∀ j, x j < (n+2)^r)
    (hs : ∀ j, s (Fin.castLE a.fits j) = x j) :
    ∃ t, Runs n (k * sizeBits n) a.probe s t ∧ t a.tmp = a.test.eval n x ∧
      ∀ j, t (Fin.castLE a.fits j) = x j := by
  unfold degree at hk
  have room : a.tmp.val + a.test.extra < a.regs := by unfold tmp regs; dsimp; omega
  obtain ⟨t, ht, et, pt⟩ := a.test.runs r (by omega : 0 < k) (by omega) hx _ _ _ room (placed hs)
  exact ⟨t, ht, et, fun j => (pt _ (placed hs j).1).trans (hs j)⟩

/-- At a loop head the scratch suffix is arbitrary. The next test is
    executed after each simultaneous assignment, including the last one. -/
theorem Returns.seek (h : a.Returns r n g x) (hk : a.degree r ≤ k)
    (hs : ∀ j, s (Fin.castLE a.fits j) = x j) :
    ∃ t, Runs n (k * sizeBits n) a.probe s t ∧ Yields n (k * sizeBits n) a.seek t g := by
  induction h generalizing s with
  | @done x bound stop answer =>
    obtain ⟨t, ht, et, pt⟩ := probe_runs hk bound hs
    unfold degree at hk
    refine ⟨t, ht, .pre (.stop (show t a.tmp ≤ 0 by omega)) ?_⟩
    rw [← answer]
    exact a.emit.yields r (by omega) (by omega) bound
      (by unfold tmp regs; dsimp; omega) (placed pt)
  | @more x bound go _ ih =>
    obtain ⟨t, ht, et, pt⟩ := probe_runs hk bound hs
    unfold degree at hk
    obtain ⟨u, hu, pu⟩ := Sim.runs a.step a.fits r (by unfold regs; omega)
      (by omega : 0 < k) (by omega) bound pt
    obtain ⟨z, hz, ez⟩ := ih pu
    refine ⟨t, ht, ?_⟩
    unfold seek at ez ⊢
    cases ez with
    | pre loop out => exact .pre (.more (show 0 < t a.tmp by omega) (.seq hu hz) loop) out

theorem at_id (hk : a.degree r ≤ k) (hi : i < (n+2)^r)
    (h : a.Returns r n g (a.initial n i)) :
    Yields n (k * sizeBits n) a.query (start a.src i) g := by
  have e : ∀ j, start a.src i (Fin.castLE a.fits j) = start a.key i j := by
    intro j
    by_cases hj : j = a.key
    · subst j; exact (put_at ..).trans (put_at ..).symm
    have hn : Fin.castLE a.fits j ≠ a.src :=
      fun eq => hj (Fin.ext (congrArg (fun z : Fin a.regs => z.val) eq))
    unfold start
    rw [put_away hn, put_away hj]
  have b : ∀ j, start a.key i j < (n+2)^r := by
    intro j
    unfold start put
    split
    · exact hi
    · exact Nat.zero_lt_of_lt hi
  obtain ⟨s, hs, ps⟩ := Sim.runs a.load a.fits r (by unfold regs; omega)
    (by unfold degree at hk; omega : 0 < k) (by unfold degree at hk; omega) b e
  obtain ⟨t, ht, out⟩ := h.seek hk ps
  exact .pre hs (.pre ht out)

theorem exact_peak (hk : a.degree r ≤ k) (hi : i < (n+2)^r)
    (h : a.Returns r n g (a.initial n i)) (q : Option Bool) :
    let w := k * sizeBits n
    let s := a.gen.start (parameter n) q (word w i)
    ∃ t, Run.iter a.gen.step s t = some (a.gen.stop g.tag (g.out w q)) ∧
      Run.peak a.gen.step a.gen.cost s t = a.regs*w+1 := by
  have he : Yields (num (parameter n)) (k * sizeBits n) a.query (start a.src i) g := by
    rw [parameter_value]; exact at_id hk hi h
  unfold degree at hk
  exact he.exact_peak (Nat.lt_of_lt_of_le hi (Expr.fit_degree n (by omega)))
    (by rw [parameter_value]; exact param_fits n (by omega)) q

#print axioms Returns.seek
#print axioms at_id
#print axioms exact_peak

end CCV.TreeCursor.Loop
