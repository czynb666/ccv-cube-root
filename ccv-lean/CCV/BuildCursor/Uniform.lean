import CCV.BuildCursor.Compose

namespace CCV.BuildCursor
open Sharing Replay IndexExpr MuxCursor

variable {α A : Type} {z i r : Nat} {a : Plan α} {p : Build A} {b : E}

/-- Insert a fragment in a larger address space. The continuation handles
    both the old prefix and future gates, with the unmodified query ID. -/
def attach (b : E) (a : Plan α) (r : Nat) (rest : Code) : Code :=
  let c := a b
  let j := Expr.idNo - b
  Code.select (.iteLt .idNo b 0 (.iteLt j c.size 1 0)) (c.emit j r) rest

theorem attach_spec {R : α → A → Prop} {rest : Code} {g : Gate}
    (ha : Models z i R a p) (hi : i < (z+2)^r)
    (inside : val z i b ≤ i → i < val z i b + (p (val z i b)).size →
      (p (val z i b)).gate (i - val z i b) = g)
    (outside : i < val z i b ∨ val z i b + (p (val z i b)).size ≤ i → rest.Spec z i g) :
    (attach b a r rest).Spec z i g := by
  apply Code.select_spec
  have htest : Expr.eval z (arg i) (.iteLt .idNo b 0 (.iteLt (.idNo - b) (a b).size 1 0)) =
      (if i < val z i b then 0 else if i-val z i b < (p (val z i b)).size then 1 else 0) := by
    rw [← (ha b).size]
    rfl
  split
  · rename_i h
    rw [htest] at h
    split at h
    · omega
    split at h
    · rw [← inside (by omega) (by omega)]
      exact (ha b).gate (.idNo-b) r hi (show i-val z i b < _ by omega)
    · omega
  · rename_i h
    rw [htest] at h
    apply outside
    split at h
    · omega
    split at h <;> omega

def volume (b : E) (a : Plan α) : E := b + (a b).size
def radius (b : E) (a : Plan α) := (volume b a).degree 0

/-- Evaluate the size formula at ID zero: computing the radius of the
    external query therefore never depends on a bound for the query. -/
theorem volume_bound {R : α → A → Prop} {m : Nat} (ha : Models z 0 R a p)
    (hb : val z 0 b = m) : m + (p m).size < (z+2)^(radius b a) := by
  have eq : val z 0 (volume b a) = m + (p m).size := by
    change val z 0 b + val z 0 (a b).size = _
    rw [(ha b).size, hb]
  rw [← eq]
  exact ((volume b a).small_of_bound 0 z (arg 0) (fun _ => by rw [Nat.pow_zero]; exact Nat.zero_lt_one)
    (Nat.le_refl _)).lt

def program (b : E) (a : Plan α) : Code :=
  attach b a (radius b a) (flat (.inp .idNo) (radius b a))

theorem program_radius (b : E) (a : Plan α) : radius b a ≤ (program b a).radius :=
  Nat.le_trans (flat_le _ _) (Code.select_right ..)

variable {m : Nat} {R : Nat → α → A → Prop}

theorem segment (ha : ∀ i, Models z i (R i) a p) (hb : ∀ i, val z i b = m)
    (rest : Code) :
    let c := attach b a (radius b a) rest
    PackRuns c.gen (parameter z) (c.width z) (c.space z) m (p m) := by
  intro c j hj
  have hi := Nat.lt_trans (Nat.add_lt_add_left hj m) (volume_bound (ha 0) (hb 0))
  refine (attach_spec (b := b) (rest := rest) (g := (p m).gate j) (ha (m+j)) hi ?_ ?_).runs
  · rw [hb, Nat.add_sub_cancel_left]; exact fun _ _ => rfl
  · rw [hb]; intro h; omega

theorem program_spec (ha : ∀ i, Models z i (R i) a p) (hb : ∀ i, val z i b = m)
    (safe : Safe m (p m)) (hi : i < (fromInputs m p).size) :
    (program b a).Spec z i ((fromInputs m p).gate i) := by
  change i < m + (p m).size at hi
  have h := Nat.lt_trans hi (volume_bound (ha 0) (hb 0))
  change (program b a).Spec z i ((extend (inputsDag m) (p m)).gate i)
  rw [extend_decode (d := inputsDag m) safe hi]
  change (program b a).Spec z i (if i < m then .inp i else (p m).gate (i-m))
  apply attach_spec (ha i) h
  · rw [hb]; intro lo _; rw [ite_eq_right (Nat.not_lt.mpr lo)]
  · rw [hb]; intro ho
    rw [ite_eq_left (show i < m by omega)]
    exact flat_spec (.inp .idNo) h

theorem uniform {P : Nat → Build A} {M : Nat → Nat} {Q : Nat → Nat → α → A → Prop}
    (ha : ∀ z i, Models z i (Q z i) a (P z)) (hb : ∀ z i, val z i b = M z)
    (safe : ∀ z, Safe (M z) (P z (M z))) :
    let c := program b a
    LogUniform c.gen (fun z => fromInputs (M z) (P z)) c.exponent c.budget := by
  have bound (z : Nat) := Nat.le_of_lt (volume_bound (ha z 0) (hb z 0))
  exact (program b a).uniform (radius b a) (program_radius b a) bound
    (fun z => Nat.le_trans (Nat.le_add_right _ _) (bound z))
    (fun z _ hi => program_spec (ha z) (hb z) (safe z) hi)

/-- Query the output field separately; no traversal of the gate graph. -/
def output (b : E) (a : Plan Wire) : E := read (a b).out .idNo

theorem output_returns {a : Plan Wire} {p : Build Bus} (ha : Models z i (BusOK z i) a p)
    (b : E) (hi : i < (z+2)^r) :
    (output b a).Returns r z i ((p (val z i b)).out i) := by
  have eq : val z i (output b a) = (p (val z i b)).out i := (ha b).out.read .idNo
  rw [← eq]
  exact Expr.returns _ r hi

#print axioms attach_spec
#print axioms volume_bound
#print axioms segment
#print axioms program_spec
#print axioms uniform
#print axioms output_returns

end CCV.BuildCursor
