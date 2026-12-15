import CCV.TreeCursor.Ports

namespace CCV.TreeCursor
open Registers Replay Sharing IndexExpr

namespace Sheet

/-- A second, complete layout: read the repeating seed, square the relation,
    then extract port bits. Only the display's port bands are intended to
    coincide with the original display. -/
def mixed (w n m t : Nat) : RowLayout.Table :=
  if t < Encoding.height w n m + 2 then body w n m t else
    fun p q => RowLayout.portExpr n (RowLayout.prev w n m (t-1)) (p - 11*n) q

theorem mixed_valid (w n m : Nat) :
    (RowLayout.sheet w n m (mixed w n m)).Valid (RowLayout.steps w n m) := by
  apply RowLayout.sheet_valid
  intro t p q
  unfold mixed body
  split
  · split
    · exact Nat.zero_le _
    · exact RowLayout.compose_depth _ _ _ _ _ _
  · exact RowLayout.portExpr_depth (t := RowLayout.prev w n m (t-1))
      (fun _ _ => Nat.le_refl _) w n m (p - 11*n) q

end Sheet

namespace Shape
variable (s : Shape)

def runSheet (z : Nat) (F : Nat → RowLayout.Table) :=
  (RowLayout.sheet (s.W z) (s.N z) (s.M z) F).dag (s.H z + 3)

def sound (z : Nat) (F : Nat → RowLayout.Table) :=
  (RowLayout.sheet (s.W z) (s.N z) (s.M z) F).Valid (s.H z + 3)

def blend (z : Nat) := s.runSheet z (Sheet.mixed (s.W z) (s.N z) (s.M z))

def cellGate (z t u j : Nat) (e : Words.Expr) : Gate :=
  let a := s.table z
  slot (a.wire a.inputs id) a.height (Encoding.Circuit.clip (a.count t) e) (a.base t u) j

variable {s} {z t u j i : Nat} {F : Nat → RowLayout.Table}

theorem sheet_input (ok : s.sound z F) (hi : i < (s.table z).inputs) :
    (s.runSheet z F).gate i = .inp i := by
  let a := RowLayout.sheet (s.W z) (s.N z) (s.M z) F
  have lt : i < (a.dag (s.H z + 3)).size := Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)
  exact (a.query_eq ok lt).trans (ite_eq_left hi)

/-- The layer schedule changes only the expression. The physical frame and
    all references are independent of that schedule. -/
theorem At.gate (a : s.At z i t u j) (ok : s.sound z F) (ht : t < s.H z + 3) :
    (s.runSheet z F).gate i = s.cellGate z t u j
      (F t (u / RowLayout.pitch (s.N z)) (u % RowLayout.pitch (s.N z))) := by
  let L := RowLayout.sheet (s.W z) (s.N z) (s.M z) F
  have e := L.gate_at (k := s.H z + 3) (t := t) (i := u) (j := j) ok ht a.lane a.slot
  exact (congrArg (s.runSheet z F).gate a.addr).trans e

theorem At.body (a : s.At z i t u j) (ht : t < s.H z + 3) :
    (s.family z).gate i = s.cellGate z t u j
      (Sheet.body (s.W z) (s.N z) (s.M z) t (u / RowLayout.pitch (s.N z))
        (u % RowLayout.pitch (s.N z))) :=
  a.gate (F := Sheet.body (s.W z) (s.N z) (s.M z)) (Sheet.valid (s.W z) (s.N z) (s.M z)) ht

theorem At.same (a : s.At z i t u j) (ok : s.sound z F) (ht : t < s.H z + 2)
    (e : F t = Sheet.body (s.W z) (s.N z) (s.M z) t) :
    s.route.Matches z i ((s.runSheet z F).gate i) := by
  have h : t < s.H z + 3 := by omega
  have eq : (s.runSheet z F).gate i = (s.family z).gate i := by
    rw [a.gate ok h, a.body h, e]
  rw [eq]
  exact route_left (by rwa [a.fields.1]) (s.square_spec z i (a.lt h))

theorem At.display (a : s.At z i (s.H z + 2) u j) (ok : s.sound z F)
    (e : F (s.H z + 2) (u / RowLayout.pitch (s.N z)) (u % RowLayout.pitch (s.N z)) =
      RowLayout.portExpr (s.N z) (RowLayout.prev (s.W z) (s.N z) (s.M z) (s.H z + 2 - 1))
        (u / RowLayout.pitch (s.N z) - 11*s.N z) (u % RowLayout.pitch (s.N z))) :
    s.route.Matches z i ((s.runSheet z F).gate i) := by
  rw [a.gate ok (Nat.lt_succ_self _), e]
  exact a.route_right

theorem blend_spec (s : Shape) (z i : Nat) (hi : i < (s.blend z).size) :
    s.route.Matches z i ((s.blend z).gate i) := by
  have ok : s.sound z (Sheet.mixed (s.W z) (s.N z) (s.M z)) :=
    Sheet.mixed_valid (s.W z) (s.N z) (s.M z)
  unfold blend
  by_cases hp : i < (s.table z).inputs
  · rw [sheet_input ok hp]
    exact route_input hp
  obtain ⟨t, u, j, a, ht⟩ := unpack (Nat.le_of_not_lt hp) hi
  by_cases lt : t < s.H z + 2
  · exact a.same ok lt (ite_eq_left lt)
  have he : t = s.H z + 2 := by omega
  subst t
  apply a.display ok
  rw [Sheet.mixed, ite_eq_right (by exact lt)]

theorem blend_uniform (s : Shape) :
    LogUniform s.route.gen s.blend (s.route.exponent s.power) (s.route.budget s.power) :=
  s.route.uniform s.power (fun z => Nat.le_of_lt (s.size z)) s.inputs s.blend_spec

#print axioms Sheet.mixed_valid
#print axioms At.gate
#print axioms At.same
#print axioms At.display
#print axioms blend_spec
#print axioms blend_uniform

end Shape
end CCV.TreeCursor
