import CCV.TreeCursor.Mixed
import CCV.RowLayout.Query

namespace CCV.TreeCursor.Shape
open Registers Replay Sharing IndexExpr

variable (s : Shape)

def Band (z t p : Nat) : Prop :=
  (0 < t ∧ t ≤ s.H z) ∨ (t = s.H z + 2 ∧ 11*s.N z ≤ p ∧ p < 11*s.N z + 2*s.N z)

/-- Physical addresses in the original schedule. This does not depend on
    whether a descriptor is valid or its comparison count fits `cap`. -/
def Known (z i : Nat) : Prop :=
  i < (s.table z).inputs ∨ ∃ t u j, s.At z i t u j ∧ s.Band z t (u / RowLayout.pitch (s.N z))

def schedule (z cap : Nat) := RowLayout.schedule (s.W z) (s.N z) (s.M z) cap

theorem original_valid (z cap : Nat) : s.sound z (s.schedule z cap) :=
  RowLayout.plan_valid (s.W z) (s.N z) (s.M z) cap

variable {s} {z i t u j p q : Nat}

theorem Known.lt (h : s.Known z i) : i < (s.family z).size := by
  rcases h with hp | ⟨_, _, _, a, b⟩
  · exact Nat.lt_of_lt_of_le hp (Nat.le_add_right _ _)
  · apply a.lt
    unfold Band at b
    omega

theorem Known.matches (h : s.Known z i) (cap : Nat) :
    s.route.Matches z i ((s.original z cap).gate i) := by
  have ok := s.original_valid z cap
  change s.route.Matches z i ((s.runSheet z (s.schedule z cap)).gate i)
  rcases h with hp | ⟨t, u, j, a, b⟩
  · rw [sheet_input ok hp]
    exact route_input hp
  rcases b with ⟨ht, hh⟩ | ⟨rfl, lo, hi⟩
  · apply a.same ok (by omega)
    cases t with
    | zero => omega
    | succ t =>
      have lt : t < Encoding.height (s.W z) (s.N z) (s.M z) := hh
      rw [schedule, RowLayout.schedule, ite_eq_left lt, Sheet.body, ite_eq_right (Nat.succ_ne_zero _)]
      rfl
  · apply a.display ok
    simp only [schedule, H, RowLayout.schedule, Nat.not_succ_lt_self, Nat.succ_ne_self, ite_false,
      RowLayout.display, ite_eq_right (Nat.not_lt.mpr lo), ite_eq_left hi]
    rfl

theorem Known.runs (h : s.Known z i) (cap : Nat) :
    GateRuns s.route.gen (parameter z) (s.route.exponent s.power * sizeBits z)
      (s.route.budget s.power * sizeBits z) i ((s.original z cap).gate i) :=
  (h.matches cap).runs (Nat.lt_trans h.lt (s.size z))

theorem Known.lookup_runs (h : s.Known z i) (cap : Nat) :
    GateRuns s.route.gen (parameter z) (s.route.exponent s.power * sizeBits z)
      (s.route.budget s.power * sizeBits z) i
      (RowLayout.lookupGate (RowLayout.plan (s.W z) (s.N z) (s.M z) cap) i) := by
  let a := RowLayout.plan (s.W z) (s.N z) (s.M z) cap
  have e := a.query_eq (k := s.H z + 3) (u := i) (s.original_valid z cap) h.lt
  rw [RowLayout.lookupGate_eq, ← e]
  exact h.runs cap

theorem Known.exact_peak (h : s.Known z i) (cap : Nat) (pin : Option Bool) :
    let w := s.route.exponent s.power * sizeBits z
    let C := s.route.gen
    let start := C.start (parameter z) pin (word w i)
    let g := (s.original z cap).gate i
    ∃ t, Run.iter C.step start t = some (C.stop g.tag (g.out w pin)) ∧
      Run.peak C.step C.cost start t = s.route.machine.regs*w+1 :=
  (h.matches cap).exact_peak (Nat.lt_trans h.lt (s.size z)) pin

theorem middle_known (a : s.At z i t u j) (ht : 0 < t) (hh : t ≤ s.H z) : s.Known z i :=
  .inr ⟨t, u, j, a, .inl ⟨ht, hh⟩⟩

theorem port_known (hp : p < 2*s.N z) (hq : q < RowLayout.pitch (s.N z))
    (hj : j < slots (s.table z).height) :
    s.Known z ((s.table z).base (s.H z + 2) (RowLayout.index (s.N z) (11*s.N z+p) q) + j) := by
  have hrow : 11*s.N z+p < RowLayout.bands (s.N z) := by unfold RowLayout.bands; omega
  refine .inr ⟨_, _, _, ⟨rfl, lane_bound hrow hq, hj⟩, .inr ⟨rfl, ?_⟩⟩
  rw [RowLayout.index, (lane_unpack _ hq).1]
  omega

theorem port_root (s : Shape) (z : Nat) (hp : p < 2*s.N z) (hq : q < RowLayout.pitch (s.N z)) :
    s.Known z (RowLayout.address (s.W z) (s.N z) (s.M z) (11*s.N z+p) q) :=
  port_known hp hq (j := slots (s.table z).height - 1) (by have := slots_pos (s.table z).height; omega)

#print axioms Known.matches
#print axioms Known.runs
#print axioms Known.lookup_runs
#print axioms Known.exact_peak
#print axioms port_known
#print axioms port_root

end CCV.TreeCursor.Shape
