import CCV.Generator.Layout

namespace CCV.Generator

open CCV.Replay

variable {g : Gen} {base exit n m : Nat} {l r : Table} {p : List Bool} {q : Option Bool}
  {S : Nat} {c : Cmd} {s t : Store} {a : Prog} {tag : Tag} {out : List Bool}

/-- A piece of code embedded in a larger finite table. -/
structure Contains (g : Gen) (base count : Nat) (code : Table) : Prop where
  fit : base + count ≤ g.states
  fetch : ∀ i, base ≤ i → i < base + count → ∀ v : View,
    g.table (label g.first i) v.q v.param v.main v.aux = (code i v).lower g.first

theorem Contains.split (h : Contains g base (n + m) (joinAt (base + n) l r)) :
    Contains g base n l ∧ Contains g (base + n) m r := by
  have := h.fit
  refine ⟨⟨by omega, ?_⟩, ⟨by omega, ?_⟩⟩
  · intro i lo hi v
    simpa only [joinAt, ite_eq_left hi] using h.fetch i lo (by omega) v
  · intro i lo hi v
    simpa only [joinAt, ite_eq_right (Nat.not_lt.mpr lo)] using h.fetch i (by omega) (by omega) v

theorem Prog.contains (a : Prog) : Contains a.compile 0 a.width (a.emit 0) := by
  refine ⟨Nat.zero_add _ ▸ Nat.le_refl _, ?_⟩
  intro i _ hi v
  have h : i < a.width := by omega
  simp only [compile, label_val _ h]

def atPC (g : Gen) (p : List Bool) (q : Option Bool) (pc : Nat) (s : Store) : g.Cfg :=
  .active p s.rest q (label g.first pc) s.main s.aux

theorem Contains.go {f : View → Inst} {op : Tick} (h : Contains g base 1 (row f))
    (he : f (s.view q) = .go exit op) :
    g.step (atPC g p q base s) = some (atPC g p q exit (op.apply p s)) := by
  have e := h.fetch base (Nat.le_refl _) (Nat.lt_succ_self _) (s.view q)
  rw [row, he] at e
  simp only [Store.view, Inst.lower] at e
  rw [atPC, Gen.step, e]
  rfl

theorem Contains.halt {r : List Bool} (h : Contains g base 1 (row (fun _ => .halt tag))) :
    g.step (atPC g p q base ⟨r, out, []⟩) = some (g.stop tag out) := by
  have e := h.fetch base (Nat.le_refl _) (Nat.lt_succ_self _) ⟨q, r.head?, out.head?, none⟩
  simp only [row, Inst.lower] at e
  simp only [atPC, Gen.step, List.head?_nil, e]

theorem Contains.yes {f : View → Bool} {x y : Nat}
    (h : Contains g base 1 (row (test f x y))) (he : f (s.view q) = true) :
    g.step (atPC g p q base s) = some (atPC g p q x s) :=
  h.go (op := .idle) (s := s) (q := q) (by simp [test, he])

theorem Contains.no {f : View → Bool} {x y : Nat}
    (h : Contains g base 1 (row (test f x y))) (he : f (s.view q) = false) :
    g.step (atPC g p q base s) = some (atPC g p q y s) :=
  h.go (op := .idle) (s := s) (q := q) (by simp [test, he])

/-- The continuation may itself be a loop header. All tests, including the
    last false test, are actual `Gen.step`s at unchanged stack height. -/
theorem Exec.run (h : Exec p q S c s t)
    (hc : Contains g base c.width (c.emit base exit)) (hx : exit < g.states) :
    Run g.step g.cost S (atPC g p q base s) (atPC g p q exit t) := by
  induction h generalizing base exit with
  | act hs ht =>
    rw [Cmd.width, Cmd.emit] at hc
    exact .single (hc.go rfl) hs ht
  | @seq a b _ _ _ _ _ ia ib =>
    rw [Cmd.width, Cmd.emit] at hc
    obtain ⟨ha, hb⟩ := hc.split
    have := b.pos
    have := hb.fit
    exact (ia ha (by omega)).trans (ib hb hx)
  | yes e h ih =>
    rw [Cmd.width, Cmd.emit] at hc
    obtain ⟨guard, branches⟩ := hc.split
    exact .cons (guard.yes e) h.start_le (ih branches.split.1 hx)
  | no e h ih =>
    rw [Cmd.width, Cmd.emit] at hc
    obtain ⟨guard, branches⟩ := hc.split
    exact .cons (guard.no e) h.start_le (ih branches.split.2 hx)
  | stop e hs =>
    rw [Cmd.width, Cmd.emit] at hc
    exact .single (hc.split.1.no e) hs hs
  | more e h _ ih ik =>
    have back := ik hc hx
    rw [Cmd.width, Cmd.emit] at hc
    obtain ⟨guard, body⟩ := hc.split
    exact .cons (guard.yes e) h.start_le ((ih body guard.fit).trans back)

theorem Done.run (h : Done p q S a s tag out)
    (hc : Contains g base a.width (a.emit base)) :
    Run g.step g.cost S (atPC g p q base s) (g.stop tag out) := by
  induction h generalizing base with
  | ret h =>
    rw [Prog.width, Prog.emit] at hc
    exact .single hc.halt h h
  | @pre c k _ _ _ _ h _ ih =>
    rw [Prog.width, Prog.emit] at hc
    obtain ⟨ha, hb⟩ := hc.split
    have := k.pos
    have := hb.fit
    exact (h.run ha (by omega)).trans (ih hb)
  | yes e h ih =>
    rw [Prog.width, Prog.emit] at hc
    obtain ⟨guard, branches⟩ := hc.split
    exact .cons (guard.yes e) h.start_le (ih branches.split.1)
  | no e h ih =>
    rw [Prog.width, Prog.emit] at hc
    obtain ⟨guard, branches⟩ := hc.split
    exact .cons (guard.no e) h.start_le (ih branches.split.2)

theorem Done.compile {addr : List Bool} (h : Done p q S a ⟨p, addr, []⟩ tag out) :
    Run a.compile.step a.compile.cost S (a.compile.start p q addr) (a.compile.stop tag out) := by
  have e : label a.compile.first 0 = a.compile.first := by
    apply Fin.ext
    exact label_val _ a.pos
  simpa only [atPC, e, Gen.start] using h.run a.contains

theorem Prog.realizes {d : Dag} {w : Nat}
    (h : ∀ i, i < d.size → ∀ q, Done p q S a ⟨p, word w i, []⟩
      (d.gate i).tag ((d.gate i).out w q)) : a.compile.Realizes p d w S :=
  fun i hi q => (h i hi q).compile

#print axioms Exec.run
#print axioms Done.compile
#print axioms Prog.realizes

end CCV.Generator
