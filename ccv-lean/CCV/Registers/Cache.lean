import CCV.Registers.Start

namespace CCV.Registers.Cache

open CCV.Generator CCV.Replay

/-- Store the absolute cuts as data before running Lean examples. Keeping
    each row symbolic avoids materializing 81 actions per compiled state. -/
inductive Book where
  | leaf (f : View → Inst)
  | node (cut : Nat) (l r : Book)

def Book.read : Book → Nat → View → Inst
  | .leaf f, _, v => f v
  | .node cut l r, i, v => if i < cut then l.read i v else r.read i v

private theorem Book.leaf_read (f : View → Inst) : (Book.leaf f).read = row f := rfl

private theorem Book.node_read (cut : Nat) (l r : Book) :
    (Book.node cut l r).read = joinAt cut l.read r.read := by
  funext i v
  simp only [Book.read, joinAt]
  split <;> rfl

def cmd : Cmd → Nat → Nat → Book
  | .act f, _, exit => .leaf (fun v => .go exit (f v))
  | .seq a b, base, exit =>
    let m := base + a.width
    .node m (cmd a base m) (cmd b m exit)
  | .branch f a b, base, exit =>
    let m := base + 1 + a.width
    .node (base+1) (.leaf (Generator.test f (base+1) m))
      (.node m (cmd a (base+1) exit) (cmd b m exit))
  | .loop f a, base, exit =>
    .node (base+1) (.leaf (Generator.test f (base+1) exit)) (cmd a (base+1) base)

def prog : Prog → Nat → Book
  | .ret tag, _ => .leaf (fun _ => .halt tag)
  | .pre c k, base =>
    let m := base + c.width
    .node m (cmd c base m) (prog k m)
  | .branch f a b, base =>
    let m := base + 1 + a.width
    .node (base+1) (.leaf (Generator.test f (base+1) m))
      (.node m (prog a (base+1)) (prog b m))

theorem cmd_read (c : Cmd) (b e : Nat) : (cmd c b e).read = c.emit b e := by
  induction c generalizing b e <;> simp only [cmd, Book.leaf_read, Book.node_read, Cmd.emit, *]

theorem prog_read (a : Prog) (b : Nat) : (prog a b).read = a.emit b := by
  induction a generalizing b <;> simp only [prog, Book.leaf_read, Book.node_read, Prog.emit, cmd_read, *]

private def load (width : Nat) (pos : 0 < width) (t : Book) : Gen where
  states := width
  first := ⟨0, pos⟩
  table pc q r x y := (t.read pc.val ⟨q, r, x, y⟩).lower ⟨0, pos⟩

def machine (a : Prog) : Gen := load a.width a.pos (prog a 0)

theorem exact (a : Prog) : machine a = a.compile := by
  unfold machine load
  rw [prog_read]
  rfl

def solve (a b : Prog) (p x addr : List Bool)
    (h : Acc (Boot.Next p x) (Boot.start a.compile b.compile p addr)) : Option Bool :=
  Boot.solve (machine a) (machine b) p x addr (by rw [exact, exact]; exact h)

theorem solve_eq (a b : Prog) (p x addr : List Bool)
    (h : Acc (Boot.Next p x) (Boot.start a.compile b.compile p addr)) :
    solve a b p x addr h = Boot.solve a.compile b.compile p x addr h := by
  unfold solve
  simp only [exact]

#print axioms exact
#print axioms solve_eq

end CCV.Registers.Cache
