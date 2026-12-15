import CCV.BuildCursor.Carry
import CCV.BuildCursor.Tree

namespace CCV.BuildCursor
open Sharing Sharing.Cursor IndexExpr

variable {z i H : Nat} {P w : E} {x y : Wire} {X Y : Bus}

/-- Padded roots are physical addresses even for rows with no data bits. -/
def roots (s b : E) : Wire := b.wk + .var 0 * s.wk + (s.wk-1)

theorem roots_ok (s b : E) (z i : Nat) :
    BusOK z i (roots s b) (fun j => val z i b + j*val z i s + (val z i s-1)) := by
  intro j
  change wireVal z i b.wk j + j*wireVal z i s.wk j + (wireVal z i s.wk j - 1) = _
  rw [wk, wk]

def row (m : Mode) (P w : E) (x y : Wire) : Plan Wire := fun b =>
  let s := Carry.cells m P
  ⟨w*s, roots s b, fun j => Carry.code m P w (j/s) (b+j/s*s) (j%s) x y⟩

theorem eval_cells (m : Mode) (hp : val z i P = 2^H) :
    val z i (Carry.cells m P) = slots (height m H) := Carry.eval_cells m hp

theorem row_models {m : Mode} {p : Build Bus} (hp : val z i P = 2^H)
    (hx : BusOK z i x X) (hy : BusOK z i y Y)
    (size : ∀ b, (p b).size = val z i w * slots (height m H))
    (addr : ∀ b j, (p b).out j = root (b+j*slots (height m H)) (height m H))
    (gate : ∀ b j, (p b).gate j = rowGate m H (val z i w) X Y b j) :
    Models z i (BusOK z i) (row m P w x y) p := by
  intro b
  have hs := eval_cells m hp
  let s := Carry.cells m P
  refine ⟨?_, ?_, ?_⟩
  · change val z i w * val z i (Carry.cells m P) = _
    rw [hs, size]
  · intro j
    refine (roots_ok s b z i j).trans ?_
    change val z i b + j * val z i (Carry.cells m P) + (val z i (Carry.cells m P)-1) = _
    rw [hs, addr]; rfl
  · intro j r hi _
    rw [gate, rowGate, ← hs]
    exact Carry.spec (m := m) (n := j/s) (w := w) (b := b+j/s*s) (j := j%s) hi hp hx hy
      (show val z i j % val z i s < _ by rw [← hs]; exact Nat.mod_lt _ (hs.symm ▸ slots_pos _))

def add (P w : E) := row .plus P w
def sub (P w : E) := row .minus P w

theorem add_models (w : E) (hp : val z i P = 2^H) (hx : BusOK z i x X) (hy : BusOK z i y Y) :
    Models z i (BusOK z i) (add P w x y) (addB H (val z i w) X Y) :=
  row_models (m := .plus) (w := w) hp hx hy (fun _ => rfl) (fun _ _ => rfl) (add_gate H _ X Y)

theorem sub_models (w : E) (hp : val z i P = 2^H) (hx : BusOK z i x X) (hy : BusOK z i y Y) :
    Models z i (BusOK z i) (sub P w x y) (subB H (val z i w) X Y) :=
  row_models (m := .minus) (w := w) hp hx hy (fun _ => rfl) (fun _ _ => rfl) (sub_gate H _ X Y)

def ule (P w : E) (x y : Wire) : Plan E := fun b =>
  let s := Carry.cells .test P
  ⟨s, b+(s-1), fun j => Carry.code .test P w w b j x y⟩

theorem ule_models (w : E) (hp : val z i P = 2^H) (hx : BusOK z i x X) (hy : BusOK z i y Y) :
    Models z i (PinOK z i) (ule P w x y) (uleB H (val z i w) X Y) := by
  intro b
  refine ⟨eval_cells .test hp, congrArg (fun s => val z i b+(s-1)) (eval_cells .test hp), ?_⟩
  intro j r hi hj
  rw [ule_gate]
  exact Carry.spec (m := .test) (w := w) (n := w) (b := b) (j := j) hi hp hx hy hj

def adder (P w : E) : Merge :=
  ⟨w * Carry.cells .plus P, roots (Carry.cells .plus P), add P w⟩

theorem add_size (w : E) (hp : val z i P = 2^H) :
    val z i (adder P w).width = addN H (val z i w) :=
  congrArg (val z i w * ·) (eval_cells .plus hp)

theorem adder_law (w : E) (hp : val z i P = 2^H) :
    (adder P w).Law z i (addB H (val z i w)) (fun b => (addB H (val z i w) id id b).out) := by
  refine ⟨fun _ _ _ => (add_size w hp).symm, fun _ _ _ => rfl, ?_,
    fun hx hy => add_models w hp hx hy⟩
  intro b j
  refine (roots_ok (Carry.cells .plus P) b z i j).trans ?_
  rw [eval_cells .plus hp]; rfl

#print axioms row_models
#print axioms add_models
#print axioms sub_models
#print axioms ule_models
#print axioms adder_law

end CCV.BuildCursor
