import CCV.MixedStatic.Graph

namespace CCV.MixedStatic
open Sharing MixedSchedule MixedClear
open MixedBridge (precision)

variable {m P k j z p l : Nat} {F : Field}

theorem entryPorts_bounds (m P k z : Nat) (den : Bool) (hl : l < precision P k + 2) :
    z ≤ wire (entryPorts m P k z) den l ∧ wire (entryPorts m P k z) den l < z+entryN m P k := by
  let N := MixedProbe.cost m P (k+1)
  let h := MixedInput.height m P (k+1)
  let W := (precision P k + 2)*N
  have lane (a : Nat) : a ≤ root (a+l*N) h ∧ root (a+l*N) h < a+W :=
    ⟨Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _),
      Nat.lt_of_lt_of_le (root_lt _ h) (Mantissa.end_lane hl a N)⟩
  cases den with
  | false =>
    exact ⟨(lane z).1, Nat.lt_of_lt_of_le (lane z).2
      (Nat.add_le_add_left (Nat.le_add_right W W) z)⟩
  | true =>
    exact ⟨Nat.le_trans (Nat.le_add_right z W) (lane (z+W)).1,
      Nat.lt_of_lt_of_eq (lane (z+W)).2 (Nat.add_assoc z W W)⟩

/-- All aliases, including the two shared literal gates, are in the new block. -/
theorem staticPorts_bounds (m z : Nat) (hp : p < variables P (k+1))
    (hf : F.InRange (variables P (k+1))) (den : Bool) (hl : l < precision P k + 2) :
    let a := address (staticPorts m P k z) p F den l
    z ≤ a ∧ a < z+staticN m P k := by
  let zero : Port := ⟨fun _ => z, fun l => if l = 0 then z+1 else z⟩
  have hz : z ≤ wire zero den l ∧ wire zero den l < z+2 := by
    cases den <;> by_cases h : l = 0 <;> simp [wire, zero, h]
  let n := variables P (k+1)
  let e := entryN m P k
  let a := z+2+p*((n+1)*e)
  have hc (c : Nat) (h : c < n+1) :
      let b := wire (entryPorts m P k (a+c*e)) den l
      z ≤ b ∧ b < z+tableN n e := by
    obtain ⟨hb,he⟩ := entryPorts_bounds m P k (a+c*e) den hl
    have ha : a+((n+1)*e) ≤ z+2+n*((n+1)*e) := Mantissa.end_lane hp (z+2) _
    have hce := Mantissa.end_lane h a e
    exact ⟨Nat.le_trans (by unfold a; omega) hb,
      Nat.lt_of_lt_of_le he (Nat.le_trans hce (Nat.le_trans ha (Nat.le_of_eq (Nat.add_assoc ..))))⟩
  dsimp only [address, staticPorts, staticN]
  split
  · cases F <;> exact hz
  · cases F with
    | u => exact hc 0 (Nat.succ_pos _)
    | A r => exact hc (r+1) (Nat.succ_lt_succ hf)
    | Q => exact ⟨hz.1, Nat.lt_of_lt_of_le hz.2
        (Nat.add_le_add_left (Nat.le_add_right 2 (n*((n+1)*e))) z)⟩

theorem graph_pin (m j : Nat) (hp : p < variables P (k+1))
    (hf : F.InRange (variables P (k+1))) (den : Bool) (hl : l < precision P k + 2) :
    let C := graph m P k j
    let a := address (ports m P k) p F den l
    (MixedInput.circuit m P (k+1)).size ≤ a ∧ a < C.size ∧ C.depth a ≤ totalD m P k := by
  let A := MixedInput.circuit m P (k+1)
  obtain ⟨hs,he⟩ := staticPorts_bounds m A.size hp hf den hl
  have hsize : (graph m P k j).size = A.size + staticN m P k := by
    rw [graph,compile,extend_size,attached,static_size]
  rw [← hsize] at he
  exact ⟨hs,he,(graph_built m P k j).2.2 _ he⟩

#print axioms entryPorts_bounds
#print axioms staticPorts_bounds
#print axioms graph_pin

end CCV.MixedStatic
