import CCV.StageCursor.Main
import CCV.LayerCursor.Main

namespace CCV.BooleanUniform
open Replay Generator LayerCursor IndexExpr Model
open LayerCursor.Packed (encode shape)
open RowLayout (inputs)

def source := StageCursor.program shape

theorem complete : Packed.Complete source :=
  Packed.complete_iff.mpr fun _ _ _ _ => StageCursor.all_gates shape _

theorem uniform (S : Shape) :
    let a := StageCursor.program S
    LogUniform (Machine.gates S a) (fun z => BooleanGraph.net (Shape.dim S.w z) (Shape.dim S.n z)
      (Shape.dim S.m z) (Shape.dim S.cap z)) (Machine.exponent S a) (Machine.gateCost S a) :=
  Machine.uniform (StageCursor.all_gates S)

def solve := Packed.solve complete

theorem solve_iff (w n cap : Nat) (desc ext : List Bool) (out : Nat → Option Bool) :
    solve w n cap desc ext = some out ↔
      ∃ gs, Encoding.decodeBits w n desc = some gs ∧ Encoding.Inputs ext.length gs ∧
        gs.countP BGate.isCmp ≤ cap ∧ ∃ s, bRun (Encoding.codeInput ext) gs = some s ∧ s.out = out :=
  Packed.solve_iff complete w n cap desc ext out

theorem reject_iff (w n cap : Nat) (desc ext : List Bool) :
    solve w n cap desc ext = none ↔
      (desc.length ≠ n * Encoding.stride w ∨
        ∃ i, i < n ∧ (Encoding.readRow w i (Encoding.codeInput desc)).Malformed) ∨
      ∃ gs, Encoding.decodeBits w n desc = some gs ∧
        (¬ Encoding.Inputs ext.length gs ∨ cap < gs.countP BGate.isCmp ∨
          bRun (Encoding.codeInput ext) gs = none) := Packed.reject_iff complete w n cap desc ext

/-- All constants and both finite controls are fixed before the dimensions.
    The root request contains a tag and a logical port, not a gate number. -/
def Bound (f g : Gen) (e k c d r u : Nat) : Prop :=
  ∀ w n m cap,
    let C := BooleanGraph.net w n m cap
    let L := inputs w n m
    let z := encode w n m cap
    let P := parameter z
    let W := k * sizeBits z
    let T := Capacity.blocks cap * sizeBits L ^ 3
    C.inputs = L ∧ C.size ≤ (L+2)^e ∧
    (cap < Capacity.blocks cap ^ 3 ∧ (Capacity.blocks cap - 1)^3 ≤ cap) ∧
    (∀ i, i < C.size → C.depth i ≤ d*T) ∧ sizeBits z ≤ 6 * sizeBits L ∧
    Implements g P C W (c * sizeBits z) ∧
    ∀ q : Port, q.Valid n →
      let j := Readout.pin w n m cap q
      let req := word W (Address.request q)
      j < C.size ∧ num req = Address.request q ∧ num (word W j) = j ∧
      Run f.step f.cost (r * sizeBits z) (f.start P none req) (f.stop .inp (word W j)) ∧
      ∀ xs : List Bool,
        let init := Boot.start f g P req
        ∃ t, Run.iter (Boot.next P xs) init t = some (.eval (final g (word W j) (C.eval xs j))) ∧
          Boot.workspace P xs init t ≤ u*T

private theorem bound_of {a : MuxCursor.Code} (ha : Packed.Complete a) :
    Bound (Machine.root shape).gen (Machine.gates shape a) Packed.power (Machine.exponent shape a)
      (Machine.gateCost shape a) depthConstant (Machine.rootCost shape a) (Machine.factor shape a 6) := by
  intro w n m cap C L z P W T
  obtain ⟨he,hs,hd,_,_,_,hg⟩ := Packed.generators ha w n m cap
  refine ⟨he,hs,Capacity.blocks_spec cap,hd,Packed.bits w n m cap,hg,?_⟩
  intro q hq j req
  obtain ⟨hx,hy,_,hf⟩ := Packed.requests a w m cap hq
  refine ⟨(Readout.visible w m cap hq).1,hx,hy,hf,?_⟩
  intro xs init
  obtain ⟨t,ht,_,hw⟩ := Packed.space ha w n m cap xs hq
  rw [Packed.reads ha w n m cap xs q hq] at ht
  exact ⟨t,ht,hw⟩

/-- The circuit and deterministic workspace parts of the Boolean comparison
    theorem, in the explicit fixed-stride record encoding. -/
theorem comparisons :
    (∃ (f g : Gen) (e k c d r u : Nat), Bound f g e k c d r u) ∧
    ∀ w n cap (desc ext : List Bool) gs (s : Store Bool),
      Encoding.decodeBits w n desc = some gs → Encoding.Inputs ext.length gs →
      gs.countP BGate.isCmp ≤ cap → bRun (Encoding.codeInput ext) gs = some s →
      let C := BooleanGraph.net w n ext.length cap
      let read := fun q => C.eval (desc ++ ext) (Readout.pin w n ext.length cap q)
      read .flag = true ∧ ∀ p, p < 2*n →
        read (.present p) = (s.out p).isSome ∧ read (.value p) = (s.out p).getD false := by
  refine ⟨⟨_,_,_,_,_,_,_,_,bound_of complete⟩,?_⟩
  intro w n cap desc ext gs s hd hx hc hr C read
  have h := Packed.reads complete w n ext.length cap (desc ++ ext)
  obtain ⟨hf,_,hp⟩ := Packed.outputs complete hd hx hc hr
  refine ⟨(h .flag trivial).symm.trans hf,?_⟩
  intro p hi
  exact ⟨(h (.present p) hi).symm.trans (hp p hi).1,(h (.value p) hi).symm.trans (hp p hi).2⟩

#print axioms complete
#print axioms uniform
#print axioms solve_iff
#print axioms reject_iff
#print axioms comparisons

end CCV.BooleanUniform
