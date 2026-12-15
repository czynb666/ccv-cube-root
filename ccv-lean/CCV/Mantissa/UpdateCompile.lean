import CCV.Mantissa.UpdateSpec
import CCV.Mantissa.UpdateValue

namespace CCV.Mantissa
open Words Sharing Replay

variable {D : Dag} {xs : List Bool} {B W j d : Nat} {an aa ab ak : Bus}

private theorem readUpdate {p : Build (Bus × Bus)} {m e : Word} {value : Nat × Nat}
    (h : Spec (dagTrace (compile D p) xs) D.size p (updateN B W j) (fun u =>
      Sharing.Rep (dagTrace (compile D p) xs) (D.eval xs) (D.size+updateN B W j)
        (d+updateD B W j) B u.1 m ∧
      Sharing.Rep (dagTrace (compile D p) xs) (D.eval xs) (D.size+updateN B W j)
        (d+updateD B W j) (updateKBits (j+1)) u.2 e))
    (he : val (D.eval xs) B m = value.1 ∧ val (D.eval xs) (updateKBits (j+1)) e = value.2) :
    UpdateResult D xs p B W j d value := by
  obtain ⟨sz, safe, gate, hm, hk⟩ := compile_spec (d := D) (p := p) (x := xs) h
  refine ⟨sz, safe, gate, ?_, ?_, hm.busValue_eq.trans he.1, hk.busValue_eq.trans he.2⟩
  · exact fun i hi => ⟨Nat.lt_of_lt_of_le (hm i hi).lt (Nat.le_of_eq sz.symm), (hm i hi).depth⟩
  · exact fun i hi => ⟨Nat.lt_of_lt_of_le (hk i hi).lt (Nat.le_of_eq sz.symm), (hk i hi).depth⟩

theorem compile_updateB (hn : DivBus D B d an) (ha : DivBus D W d aa) (hb : DivBus D W d ab)
    (hk : DivBus D (updateKBits j) d ak) (hpos : 0 < busValue D xs W ab)
    (hbound : busValue D xs (updateKBits j) ak ≤ 2*j)
    (hq : 2*busValue D xs B an*busValue D xs W aa / busValue D xs W ab < 2^(B+2)) :
    UpdateResult D xs (updateB B W j an aa ab ak) B W j d
      (updateVal B (busValue D xs B an) (busValue D xs W aa) (busValue D xs W ab)
        (busValue D xs (updateKBits j) ak)) := by
  let r := updateB B W j an aa ab ak D.size
  apply readUpdate (updateB_spec ((hn.rep xs).extend r) ((ha.rep xs).extend r)
    ((hb.rep xs).extend r) ((hk.rep xs).extend r))
  exact updateWords_val (D.eval xs) (n := fun i => .var (an i)) (a := fun i => .var (aa i))
    (b := fun i => .var (ab i)) (k := fun i => .var (ak i)) hpos hbound hq

#print axioms compile_updateB

end CCV.Mantissa
