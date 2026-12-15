import CCV.DraftCursor.Plan
import CCV.NamedCursor.BootCore

namespace CCV.DraftCursor
open Replay Registers IndexExpr
open IndexExpr.Shape (dim)

namespace Plan
variable (P : Plan)

/-- Logical requests are row-major allocation coordinates, not gate IDs.
    The address control and the gate control share a single word width. -/
def Uniform (f g : Gen) (k r c : Nat) : Prop :=
  LogUniform g P.family k c ∧ ∀ z p, p < P.N z * P.M z →
    let w := k * sizeBits z
    let j := pin (P.M z) (P.N z) p
    j < (P.family z).size ∧ num (word w p) = p ∧ num (word w j) = j ∧
    Run f.step f.cost (r * sizeBits z) (f.start (parameter z) none (word w p)) (f.stop .inp (word w j))

def power := max (P.gates.degree 0) (max (P.sizeIn.degree 0) (P.sizeOut.degree 0))

theorem gates_le (z : Nat) : (P.family z).size ≤ (z+2)^P.power :=
  Nat.le_trans (P.net_driven.polynomial z) (Nat.pow_le_pow_right (by omega) (Nat.le_max_left ..))

theorem inputs_le (z : Nat) : (P.family z).inputs ≤ (z+2)^P.power :=
  Nat.le_trans (Nat.le_of_lt (dim_lt P.sizeIn z))
    (Nat.pow_le_pow_right (by omega) (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)))

theorem request_lt (z p : Nat) (hp : p < P.N z * P.M z) : p < (z+2)^P.power :=
  Nat.lt_of_lt_of_le (Nat.lt_trans hp (dim_lt P.sizeOut z))
    (Nat.pow_le_pow_right (by omega) (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..)))

theorem uniform : ∃ f g k r c, P.Uniform f g k r c := by
  obtain ⟨a,h⟩ := P.net_driven.source
  let k := NamedCursor.Bootstrap.exponent a P.root P.power
  have h₀ : P.power ≤ P.root.pin.exponent P.power :=
    Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)
  have h₁ : P.power ≤ k := Nat.le_trans h₀ (Nat.le_max_left ..)
  have hk (z : Nat) : (z+2)^P.power ≤ (z+2)^k := Nat.pow_le_pow_right (by omega) h₁
  have h₂ : a.exponent ≤ k := Nat.le_max_right ..
  refine ⟨P.root.pin.gen, a.gen, k, P.root.pin.regs*k+1, a.body.regs*k+1, ?_, ?_⟩
  · exact ⟨fun z => Nat.le_trans (P.gates_le z) (hk z),
      fun z => Nat.le_trans (P.inputs_le z) (hk z),
      fun z i hi => (h z i hi).runs_of_le h₂⟩
  · intro z p hp w j
    obtain ⟨hi,hj,hr,_⟩ := NamedCursor.Bootstrap.startup a P.root P.power (P.request_lt z p hp)
      (P.root_eq z p)
    exact ⟨pin_lt hp, num_word hi, num_word hj, hr.mono (log_budget _ k _)⟩

end Plan

/-- Canonical dimension packet. No permutation entries are sent to the
    generator. Both nonzero fields are parsed with the existing size decoder. -/
def pack (m n : Nat) := LayerCursor.Packed.encode 0 n m 0
def plan : Plan := ⟨LayerCursor.Packed.shape.m, LayerCursor.Packed.shape.n⟩

theorem unpack (m n : Nat) : plan.M (pack m n) = m ∧ plan.N (pack m n) = n := by
  obtain ⟨hw,hn,hm,hc,_⟩ := Port.digits (n := n) (cap := 0) (q := .flag) 0 m trivial
  obtain ⟨_,en,em,_⟩ := LayerCursor.Packed.unpack hw hn hm hc
  exact ⟨em,en⟩

theorem family_eq (m n : Nat) : plan.family (pack m n) = net m n := by
  rw [Plan.family, (unpack m n).1, (unpack m n).2]

theorem pack_poly {m n : Nat} (hnm : n ≤ m) : pack m n + 2 ≤ (m+2)^12 := by
  have h : RowLayout.inputs 0 n m + 2 ≤ (m+2)^2 := by
    change n*3 + m + 2 ≤ _
    rw [Nat.pow_two, Nat.add_mul, Nat.mul_add]
    omega
  rw [show 12 = 2*6 by decide, Nat.pow_mul]
  exact Nat.le_trans (LayerCursor.Packed.polynomial 0 n m 0) (Nat.pow_le_pow_left h _)

theorem pack_bits {m n : Nat} (hnm : n ≤ m) : sizeBits (pack m n) ≤ 12 * sizeBits m := by
  change (pack m n + 2).log2 < _
  apply (Nat.log2_lt (by omega)).mpr
  rw [Nat.mul_comm 12, Nat.pow_mul]
  exact Nat.lt_of_le_of_lt (pack_poly hnm) (Nat.pow_lt_pow_left
    (show m+2 < 2^sizeBits m from Nat.lt_log2_self) (by decide))

#print axioms Plan.uniform
#print axioms unpack
#print axioms family_eq
#print axioms pack_poly
#print axioms pack_bits

end CCV.DraftCursor
