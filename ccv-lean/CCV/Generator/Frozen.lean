import CCV.Generator.Compile

namespace CCV.Generator.Frozen

open CCV.Replay

structure Three (α : Type) where
  empty : α
  zero : α
  one : α

variable {α : Type}

def tabulate (f : Option Bool → α) : Three α := ⟨f none, f (some false), f (some true)⟩

def read (a : Three α) : Option Bool → α
  | none => a.empty
  | some false => a.zero
  | some true => a.one

@[simp] theorem read_tabulate (f : Option Bool → α) (x : Option Bool) :
    read (tabulate f) x = f x := by rcases x with _ | (_ | _) <;> rfl

/-- No expression trees, functions, variable-length programs, naturals for
    jumps, or arithmetic operations remain in the materialized data. -/
structure Image (n : Nat) where
  first : Fin n
  rows : Vector (Three (Three (Three (Three (Gen.Action n))))) n

def freeze (g : Gen) : Image g.states where
  first := g.first
  rows := Vector.ofFn fun i => tabulate fun q => tabulate fun r => tabulate fun x =>
    tabulate (g.table i q r x)

def Image.machine {n : Nat} (img : Image n) : Gen where
  states := n
  first := img.first
  table i q r x y := read (read (read (read img.rows[i] q) r) x) y

theorem lookup (g : Gen) (i : Fin g.states) (q r x y : Option Bool) :
    (freeze g).machine.table i q r x y = g.table i q r x y := by
  simp [Image.machine, freeze]

theorem exact (g : Gen) : (freeze g).machine = g := by
  have eq : (freeze g).machine.table = g.table := funext fun i => funext fun q =>
    funext fun r => funext fun x => funext fun y => lookup g i q r x y
  exact congrArg (fun t => Gen.mk g.states g.first t) eq

theorem realizes {a : Prog} {p : List Bool} {d : Dag} {w S : Nat}
    (h : ∀ i, i < d.size → ∀ q, Done p q S a ⟨p, word w i, []⟩
      (d.gate i).tag ((d.gate i).out w q)) :
    (freeze a.compile).machine.Realizes p d w S := by
  rw [exact]
  exact Prog.realizes h

#print axioms lookup
#print axioms exact
#print axioms realizes

end CCV.Generator.Frozen
