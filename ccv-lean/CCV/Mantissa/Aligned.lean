import CCV.Mantissa.Wires
import CCV.Mantissa.ReprCircuit

namespace CCV.Mantissa
open Words Sharing

def Aligned (v : Trace) (ρ : Env) (b d B j : Nat) (a : Bus) (x : Rat) : Prop :=
  ∃ n, Number v ρ b d (alignWidth B j) a n ∧ 0 < n ∧
    x * (2 : Rat)^(B-1+j) = (n : Rat)

def shiftBankB (m B j : Nat) (s : Bank) : Build Lines :=
  parB m (alignN B j) fun i => alignB B j (s i).2 (s i).1

variable {v : Trace} {ρ : Env} {b b' d d' B j m : Nat} {a : Bus} {r : Reg} {x : Rat}
  {s : Bank} {y : Defect.Values}

theorem Aligned.mono (h : Aligned v ρ b d B j a x) (hb : b ≤ b') (hd : d ≤ d') :
    Aligned v ρ b' d' B j a x := by
  obtain ⟨n,hn,hp,he⟩ := h
  exact ⟨n,hn.mono hb hd,hp,he⟩

theorem Register.align_spec (h : Register v ρ b d B j r x) :
    Spec v b (alignB B j r.2 r.1) (alignN B j)
      (fun a => Aligned v ρ (b+alignN B j) (d+alignD j) B j a x) := by
  obtain ⟨k,n,⟨nw,hn,en⟩,⟨kw,hk,ek⟩,hr⟩ := h
  subst n k
  apply (alignB_spec hk hn).map
  exact fun _ ha => ⟨_,⟨_,ha,alignWord_val ρ B j kw nw hr.1⟩,hr.align_pos,hr.align⟩

theorem State.shiftBank_spec (h : State v ρ b d B j m s y) :
    Spec v b (shiftBankB m B j s) (m*alignN B j)
      (fun u => ∀ i, i < m → Aligned v ρ (b+m*alignN B j) (d+alignD j) B j (u i) (y i)) := by
  apply Spec.par (fun i a => Aligned v ρ (b+m*alignN B j) (d+alignD j) B j a (y i))
  intro i hi
  apply ((h i hi).mono (Nat.le_add_right _ _) (Nat.le_refl _)).align_spec.map
  exact fun _ ha => ha.mono (end_lane hi _ _) (Nat.le_refl _)

#print axioms Register.align_spec
#print axioms State.shiftBank_spec

end CCV.Mantissa
