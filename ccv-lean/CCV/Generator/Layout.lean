import CCV.Generator.Code

namespace CCV.Generator

open CCV.Replay

/-- Absolute labels exist only during assembly. -/
inductive Inst where
  | go (dest : Nat) (op : Tick)
  | halt (tag : Tag)

abbrev Table := Nat → View → Inst

def row (f : View → Inst) : Table := fun _ => f

def joinAt (cut : Nat) (left right : Table) : Table :=
  fun i => if i < cut then left i else right i

def test (f : View → Bool) (yes no : Nat) (v : View) : Inst :=
  .go (if f v then yes else no) .idle

def Cmd.width : Cmd → Nat
  | .act _ => 1
  | .seq a b => a.width + b.width
  | .branch _ a b => 1 + (a.width + b.width)
  | .loop _ a => 1 + a.width

def Prog.width : Prog → Nat
  | .ret _ => 1
  | .pre c k => c.width + k.width
  | .branch _ a b => 1 + (a.width + b.width)

theorem Cmd.pos (c : Cmd) : 0 < c.width := by
  induction c <;> simp only [width] <;> omega

theorem Prog.pos (a : Prog) : 0 < a.width := by
  induction a <;> simp only [width] <;> omega

/-- `exit` is a statically linked continuation, not a stack of return addresses. -/
def Cmd.emit : Cmd → Nat → Nat → Table
  | .act f, _, exit => row fun v => .go exit (f v)
  | .seq a b, base, exit =>
    joinAt (base + a.width) (a.emit base (base + a.width)) (b.emit (base + a.width) exit)
  | .branch f a b, base, exit =>
    joinAt (base + 1) (row (test f (base + 1) (base + 1 + a.width)))
      (joinAt (base + 1 + a.width) (a.emit (base + 1) exit) (b.emit (base + 1 + a.width) exit))
  | .loop f a, base, exit =>
    joinAt (base + 1) (row (test f (base + 1) exit)) (a.emit (base + 1) base)

def Prog.emit : Prog → Nat → Table
  | .ret tag, _ => row fun _ => .halt tag
  | .pre c k, base =>
    joinAt (base + c.width) (c.emit base (base + c.width)) (k.emit (base + c.width))
  | .branch f a b, base =>
    joinAt (base + 1) (row (test f (base + 1) (base + 1 + a.width)))
      (joinAt (base + 1 + a.width) (a.emit (base + 1)) (b.emit (base + 1 + a.width)))

def Inst.InRange (limit : Nat) : Inst → Prop
  | .go dest _ => dest < limit
  | .halt _ => True

def Linked (base count limit : Nat) (code : Table) : Prop :=
  ∀ i, base ≤ i → i < base + count → ∀ v, (code i v).InRange limit

variable {base n m limit exit : Nat} {l r : Table}

theorem Linked.join (a : Linked base n limit l) (b : Linked (base + n) m limit r) :
    Linked base (n + m) limit (joinAt (base + n) l r) := by
  intro i hlo hhi v
  unfold joinAt
  split
  · exact a i hlo (by assumption) v
  · exact b i (by omega) (by omega) v

theorem Linked.test {f : View → Bool} {x y : Nat} (hx : x < limit) (hy : y < limit) :
    Linked base 1 limit (row (test f x y)) := by
  intro _ _ _ v
  change (if f v then x else y) < limit
  split <;> assumption

theorem Cmd.linked (c : Cmd) (hb : base + c.width ≤ limit) (he : exit < limit) :
    Linked base c.width limit (c.emit base exit) := by
  induction c generalizing base exit with
  | act => exact fun _ _ _ _ => he
  | seq a b ia ib =>
    rw [width] at hb ⊢
    rw [emit]
    have := b.pos
    exact .join (ia (by omega) (by omega)) (ib (by omega) he)
  | branch f a b ia ib =>
    rw [width] at hb ⊢
    rw [emit]
    have := b.pos
    exact .join (.test (by omega) (by omega)) (.join (ia (by omega) he) (ib (by omega) he))
  | loop f a ia =>
    rw [width] at hb ⊢
    rw [emit]
    have := a.pos
    exact .join (.test (by omega) he) (ia (by omega) (by omega))

theorem Prog.linked (a : Prog) (hb : base + a.width ≤ limit) :
    Linked base a.width limit (a.emit base) := by
  induction a generalizing base with
  | ret => exact fun _ _ _ _ => trivial
  | pre c k ik =>
    rw [width] at hb ⊢
    rw [emit]
    have := k.pos
    exact .join (c.linked (by omega) (by omega)) (ik (by omega))
  | branch f a b ia ib =>
    rw [width] at hb ⊢
    rw [emit]
    have := b.pos
    exact .join (.test (by omega) (by omega)) (.join (ia (by omega)) (ib (by omega)))

/-- `Prog.linked` excludes the fallback on every program row, even for
    observations that do not occur on runs from an actual gate. -/
def label (first : Fin n) (i : Nat) : Fin n := if h : i < n then ⟨i, h⟩ else first

theorem label_val (first : Fin n) {i : Nat} (h : i < n) : (label first i).val = i := by
  simp [label, h]

def Inst.lower (first : Fin n) : Inst → Gen.Action n
  | .go dest op => .go (label first dest) op.move op.main op.aux
  | .halt tag => .finish tag

def Prog.compile (a : Prog) : Gen where
  states := a.width
  first := ⟨0, a.pos⟩
  table pc q r x y := (a.emit 0 pc.val ⟨q, r, x, y⟩).lower ⟨0, a.pos⟩

theorem Prog.all_jumps (a : Prog) (pc : Fin a.width) (v : View) :
    (a.emit 0 pc.val v).InRange a.width :=
  a.linked (base := 0) (limit := a.width) (by omega) _ (Nat.zero_le _) (by omega) v

#print axioms Prog.all_jumps

end CCV.Generator
