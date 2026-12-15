import CCV.NamedCursor.Engine

namespace CCV.NamedCursor.Engine
open Replay Registers IndexExpr Sharing TreeCursor NamedGraph

structure Table where
  lane : Wire
  fold : Wire
  pick : Wire
  carry : Wire
  count : Wire

def Table.dispatch (a : Table) :=
  branch fields.tag 1 a.lane <| branch fields.tag 2 a.fold <|
    branch fields.tag 3 a.pick <| branch fields.tag 4 a.carry a.count

def Table.loop (a : Table) (load : Fin 11 → E) : Loop 11 :=
  let d := a.dispatch (.var 8) (.var 9) (.var 10)
  ⟨0, load, d.go, d.step, d.out⟩

def VM.Offers (A : VM) (tag : Nat) (p : Wire) : Prop :=
  ∀ x, x 0 = tag → ∀ g, A.result x (p (.var 8) (.var 9) (.var 10)) g →
    A.result x ⟨A.machine.test,A.machine.step,A.machine.emit⟩ g

theorem Table.offers (a : Table) (load : Fin 11 → E) (r z cut : Nat) :
    let A : VM := ⟨a.loop load,r,z,cut⟩
    A.Offers 0 a.lane ∧ A.Offers 1 a.fold ∧ A.Offers 2 a.pick ∧ A.Offers 3 a.carry ∧ A.Offers 4 a.count := by
  intro A
  refine ⟨?_,?_,?_,?_,?_⟩ <;> intro x hx g h <;>
    change A.result x (a.dispatch (.var 8) (.var 9) (.var 10)) g <;>
    simp only [dispatch, branch, VM.result_cond, fields, Expr.eval, hx] <;> simpa using h

def Args.Small (a : Args Nat) (B : Nat) :=
  a.tag < B ∧ a.kind < B ∧ a.a < B ∧ a.b < B ∧ a.u < B ∧ a.v < B ∧ a.w < B ∧ a.t < B

theorem VM.enter {A : VM} {tag : Nat} {p : Wire} {a : Args Nat} {e : Words.Expr}
    (h : A.Offers tag p) (ht : a.tag = tag) (ha : a.Small A.cap)
    (body : ∀ c b j, A.Tracks (frame a c b j) e p) : A.Calls a e := by
  intro k b j hb hj
  let x := frame a (slots k) b j
  have fit : ∀ i, x i < A.cap := by
    intro i
    unfold x frame
    unfold Args.Small at ha
    split <;> omega
  have hs := h x ht _ (body (slots k) b j (.var 8) (.var 9) (.var 10) k rfl hb hj)
  change (if A.machine.test.eval A.z x = 0 then A.machine.emit.eval A.z x = _
    else A.machine.Returns _ _ _ (A.machine.advance A.z x)) at hs
  split at hs
  · exact .done fit ‹_› hs
  · exact .more fit (Nat.pos_of_ne_zero ‹_›) hs

/-- Numeric data shared by proofs of the four recursive procedures. -/
structure Context where
  vm : VM
  m : Nat
  w : Nat
  n : Nat
  s : Nat
  cut : vm.cut = tape m w n
  room : 64 * 2 ^ Encoding.Extra.Named.size m w n < vm.cap

namespace Context
variable (C : Context)
def k := Encoding.Extra.Named.size C.m C.w C.n
def B := 2^C.k
def tracks := C.vm.Tracks
def calls := C.vm.Calls

theorem bounds : 0 < C.k ∧ C.k < C.B ∧ C.m + C.w + C.n < C.B ∧ 64*C.B < C.vm.cap :=
  ⟨Nat.succ_pos _, Nat.lt_two_pow_self, Encoding.Extra.fits (Nat.le_refl _), C.room⟩

end Context

structure Dims where
  m : E
  w : E
  n : E
  s : E

namespace Dims
variable (D : Dims)
def k := Roots.field D.m D.w D.n
def B := (D.m+D.w+D.n).top * 2
def cut := Roots.lengthCode D.m D.w D.n

structure Fits (C : Context) : Prop where
  m : ∀ x, D.m.eval C.vm.z x = C.m
  w : ∀ x, D.w.eval C.vm.z x = C.w
  n : ∀ x, D.n.eval C.vm.z x = C.n
  s : ∀ x, D.s.eval C.vm.z x = C.s

variable {D} {C : Context}
theorem Fits.k (h : D.Fits C) (x : X) : D.k.eval C.vm.z x = C.k := by
  change (D.m.eval C.vm.z x + D.w.eval C.vm.z x + D.n.eval C.vm.z x).log2+1 = _
  rw [h.m,h.w,h.n]; rfl

theorem Fits.B (h : D.Fits C) (x : X) : D.B.eval C.vm.z x = C.B := by
  change 2^(D.m.eval C.vm.z x + D.w.eval C.vm.z x + D.n.eval C.vm.z x).log2 * 2 = _
  rw [h.m,h.w,h.n,← Nat.pow_succ]; rfl

theorem Fits.cut (h : D.Fits C) (x : X) : D.cut.eval C.vm.z x = C.vm.cut := by
  change D.m.eval C.vm.z x + D.k.eval C.vm.z x *
    (2+D.w.eval C.vm.z x+D.n.eval C.vm.z x+D.n.eval C.vm.z x) = _
  rw [h.m,h.k,h.w,h.n,C.cut]; rfl

end Dims

#print axioms Table.offers
#print axioms VM.enter

end CCV.NamedCursor.Engine
