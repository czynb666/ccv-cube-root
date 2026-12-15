import CCV.Mantissa.ReprBasic
import CCV.Sharing.ArithShift
import CCV.Sharing.Div

namespace CCV.Mantissa
open Words Replay
open Sharing hiding Rep

/-- The shift count comes from the exponent wires, including when `j = 0`. -/
def alignWord (B j : Nat) (kw nw : Word) : Word :=
  Wire.barrel Wire.push (Wire.low B nw) kw (expWidth j)

theorem alignWord_val (ρ : Env) (B j : Nat) (kw nw : Word)
    (hk : val ρ (expWidth j) kw ≤ 2*j) :
    val ρ (alignWidth B j) (alignWord B j kw nw) = val ρ B nw * 2^val ρ (expWidth j) kw := by
  have hw : B ≤ alignWidth B j := Nat.le_add_right _ _
  rw [alignWord, Wire.left_val, Wire.low_val, Nat.min_eq_left hw,
    Nat.mul_comm, Nat.mod_eq_of_lt (align_lt_of_bounds hk (val_lt ρ B nw))]

theorem alignWord_depth {B j d : Nat} {kw nw : Word}
    (hk : Shallow (expWidth j) kw d) (hn : Shallow B nw d) :
    Shallow (alignWidth B j) (alignWord B j kw nw) (d + expWidth j * 3) :=
  Wire.left_depth (Wire.low_depth _ hn) hk

/-- Allocate a zero extension followed by one shared mux row per exponent bit. -/
def alignB (B j : Nat) (ak an : Bus) : Build Bus :=
  seqB (lowB (alignWidth B j) B an) fun a =>
  barrelB .left (alignWidth B j) a ak (expWidth j)

def alignN (B j : Nat) := lowN (alignWidth B j) + barrelN (alignWidth B j) (expWidth j)
def alignD (j : Nat) := lowD + barrelD (expWidth j)

theorem alignB_size (B j : Nat) (ak an : Bus) (b : Nat) :
    (alignB B j ak an b).size = alignN B j := rfl

theorem alignN_eq (B j : Nat) :
    alignN B j = alignWidth B j + expWidth j * (alignWidth B j * 15) := by
  rw [alignN, lowN_eq]
  rfl

theorem alignD_eq (j : Nat) : alignD j = 1 + expWidth j * 4 := rfl

variable {B j d : Nat} {ak an : Bus}

theorem alignB_spec {v : Trace} {ρ : Env} {b : Nat} {kw nw : Word}
    (hk : Sharing.Rep v ρ b d (expWidth j) ak kw) (hn : Sharing.Rep v ρ b d B an nw) :
    Spec v b (alignB B j ak an) (alignN B j)
      (fun a => Sharing.Rep v ρ (b+alignN B j) (d+alignD j) (alignWidth B j) a
        (alignWord B j kw nw)) := by
  rw [alignB, alignN, alignD, ← Nat.add_assoc b, ← Nat.add_assoc d]
  refine Spec.seq (lowB_spec (alignWidth B j) hn) ?_
  intro a ha
  exact barrelB_spec .left ha (hk.mono (Nat.le_add_right _ _) (Nat.le_add_right _ _))

theorem compile_alignB {D : Dag} {xs : List Bool}
    (hk : DivBus D (expWidth j) d ak) (hn : DivBus D B d an)
    (hbound : busValue D xs (expWidth j) ak ≤ 2*j) :
    DivResult D xs (alignB B j ak an) (alignN B j) (alignWidth B j) (d+alignD j)
      (busValue D xs B an * 2^busValue D xs (expWidth j) ak) := by
  let p := alignB B j ak an
  have h := alignB_spec ((hk.rep xs).extend (p D.size)) ((hn.rep xs).extend (p D.size))
  obtain ⟨hs, safe, gate, hr⟩ := compile_spec (d := D) (x := xs) (p := p) h
  refine ⟨hs, safe, gate, ?_, hr.busValue_eq.trans (alignWord_val _ B j _ _ hbound)⟩
  exact fun i hi => ⟨Nat.lt_of_lt_of_le (hr i hi).lt (Nat.le_of_eq hs.symm), (hr i hi).depth⟩

#print axioms alignWord_val
#print axioms alignWord_depth
#print axioms alignB_size
#print axioms alignN_eq
#print axioms alignD_eq
#print axioms alignB_spec
#print axioms compile_alignB

end CCV.Mantissa
