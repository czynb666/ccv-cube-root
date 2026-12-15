import CCV.Replay.Machine
import CCV.Replay.GenFacts

namespace CCV.Replay

variable {g : Gen} {p x : List Bool} {budget : Nat}

def query (root : List Bool) (past todo : List Frame) (addr : List Bool) : State g :=
  ⟨.query, root, addr, [], past, todo, []⟩

def reply (root : List Bool) (past todo : List Frame) (t : Tag) (out : List Bool) : State g :=
  ⟨.reply t, root, out, [], past, todo, []⟩

def withGen (root : List Bool) (past todo : List Frame) : g.Cfg → State g
  | .active _ r q k a b => ⟨.generate q k, root, a, b, past, todo, r⟩
  | .stopped t out => reply root past todo t out

def withScan (root : List Bool) (past : List Frame) : Scan.Cfg → State g
  | .borrow r a b => ⟨.borrow, root, a, b, past, [], r⟩
  | .restore r a b => ⟨.restore, root, a, b, past, [], r⟩
  | .clear v b => ⟨.clear v, root, [], b, past, [], []⟩
  | .done v => leave root past v

section
variable (root : List Bool) (past todo : List Frame)

theorem withGen_cost (a : g.Cfg) :
    cost (withGen root past todo a) =
      root.length + g.cost a + 4 * (past.length + todo.length) := by
  cases a <;> simp [cost, withGen, reply, Gen.cost, Nat.add_assoc]

private theorem lower_edit (e : Gen.Edit) (xs : List Bool) :
    e.lower.act xs = e.apply xs := by cases e <;> rfl

private theorem lower_move (m : Gen.Move) (p x r : List Bool) :
    m.lower.act p x r = m.read p r := by cases m <;> rfl

theorem withGen_step {q : Option Bool} {s t : g.Cfg} (hs : g.ReadOnly p q s)
    (h : g.step s = some t) :
    step p x (withGen root past todo s) = some (withGen root past todo t) := by
  cases s with
  | stopped => cases h
  | active p' r q' k a b =>
    have hp : p' = p := hs.1
    subst p'
    cases he : g.table k q' r.head? a.head? b.head? with
    | go k' m u v =>
      simp only [Gen.step, he, Option.some.injEq] at h
      subst t
      simp only [withGen, step, dispatch, he, Option.map_some, fire, lower_move, lower_edit]
      rfl
    | finish tag =>
      cases b <;> simp only [Gen.step, he, Option.some.injEq] at h <;> subst t <;>
        simp only [withGen, step, dispatch, he] <;> rfl

theorem withGen_run {q : Option Bool} {s t : g.Cfg} {space : Nat}
    (hs : g.ReadOnly p q s) (r : Run g.step g.cost space s t)
    (hb : root.length + space + 4 * (past.length + todo.length) ≤ budget) :
    Segment p x budget (withGen root past todo s) (withGen root past todo t) := by
  induction r with
  | refl h => exact .refl (by rw [withGen_cost]; omega)
  | cons h hc _ ih =>
    exact .cons (withGen_step root past todo hs h) (by rw [withGen_cost]; omega)
      (ih (hs.next h))

/-- One query transfer and the full run of the generator, preserving both
    halves of the replay path. The returned address is its main stack. -/
theorem generate {d : Dag} {space w i : Nat} (hg : g.Realizes p d w space)
    (hi : i < d.size)
    (hb : root.length + space + 4 * (past.length + todo.length) ≤ budget) :
    Segment (g := g) p x budget (query root past todo (word w i))
      (reply root past todo (d.gate i).tag ((d.gate i).out w (todo.head?.map Frame.dir))) := by
  let q := todo.head?.map Frame.dir
  have r := withGen_run (x := x) root past todo (g.readOnly_start p q (word w i)) (hg i hi q) hb
  refine .cons (u := withGen root past todo (g.start p q (word w i))) rfl ?_ r
  exact r.start_le

theorem withScan_cost (s : Scan.Cfg) :
    cost (withScan (g := g) root past s) = root.length + Scan.cost s + 4 * past.length := by
  cases s <;> simp [cost, withScan, leave, Scan.cost, Nat.add_assoc]

theorem withScan_step (s t : Scan.Cfg) (h : Scan.step s = some t) :
    step (g := g) p x (withScan root past s) = some (withScan root past t) := by
  cases s with
  | borrow r a b =>
    cases a with
    | nil => cases h; rfl
    | cons v a => cases v <;> cases h <;> rfl
  | restore r a b => cases b <;> cases h <;> rfl
  | clear v b => cases b <;> cases h <;> rfl
  | done => cases h

theorem scan_input {j w : Nat} (hj : j < 2 ^ w)
    (hb : root.length + w + 4 * past.length ≤ budget) :
    Segment (g := g) p x budget (reply root past [] .inp (word w j))
      (leave root past (x[j]?.getD false)) := by
  have r := Scan.correct_total x (word w j)
  rw [length_word, num_word hj] at r
  refine .cons (u := withScan root past (Scan.start x (word w j))) rfl ?_ ?_
  · simpa [cost, reply] using hb
  · exact r.map (withScan root past) (withScan_step root past)
      (by intro a ha; rw [withScan_cost]; omega)

end

#print axioms generate
#print axioms scan_input

end CCV.Replay
