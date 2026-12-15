import CCV.MixedCursor.Tree

namespace CCV.TermCursor
open BuildCursor MixedCursor
open Sharing (Build Bus)
open MixedClear (Port)

set_option autoImplicit false

variable {z i : Nat} {p : Build Port} {a d : Plan Fraction} {u v : E}

private theorem switch_bus {x y : Wire} {X : Bus}
    (hl : val z i u < val z i v → BusOK z i x X)
    (hr : val z i v ≤ val z i u → BusOK z i y X) : BusOK z i (switch u v x y) X := by
  intro t
  change (if wireVal z i u.wk t < wireVal z i v.wk t then wireVal z i x t
    else wireVal z i y t) = _
  rw [wk, wk]
  split
  · exact hl ‹_› t
  · exact hr (Nat.le_of_not_lt ‹_›) t

/-- The opcode controls the generator, not a new gate in the circuit. -/
private def branch (u v : E) (a d : Plan Fraction) : Plan Fraction := fun b =>
  let l := a b
  let r := d b
  ⟨.iteLt u v l.size r.size,
    ⟨switch u v l.out.num r.out.num, switch u v l.out.den r.out.den⟩,
    fun j k => dispatch u v (l.emit j k) (r.emit j k)⟩

private theorem branch_models
    (hl : val z i u < val z i v → Models z i (FractionOK z i) a p)
    (hr : val z i v ≤ val z i u → Models z i (FractionOK z i) d p) :
    Models z i (FractionOK z i) (branch u v a d) p := by
  intro b
  refine ⟨?_, ⟨switch_bus (fun h => (hl h b).out.num) (fun h => (hr h b).out.num),
    switch_bus (fun h => (hl h b).out.den) (fun h => (hr h b).out.den)⟩,
    fun j r hi hj => dispatch_spec (fun h => (hl h b).gate j r hi hj)
      (fun h => (hr h b).gate j r hi hj)⟩
  change (if val z i u < val z i v then val z i (a b).size else val z i (d b).size) = _
  split
  · exact (hl ‹_› b).size
  · exact (hr (Nat.le_of_not_lt ‹_›) b).size

def pick (tag : E) (f : Nat → Plan Fraction) : Nat → Plan Fraction
  | 0 => f 0
  | k+1 => branch tag (.lit (k+1)) (pick tag f k) (f (k+1))

theorem pick_models {tag : E} {f : Nat → Plan Fraction} {k : Nat}
    (ht : val z i tag ≤ k) (hf : Models z i (FractionOK z i) (f (val z i tag)) p) :
    Models z i (FractionOK z i) (pick tag f k) p := by
  induction k with
  | zero => rw [Nat.eq_zero_of_le_zero ht] at hf; exact hf
  | succ k ih =>
    rw [pick]
    apply branch_models
    · intro h; exact ih (Nat.le_of_lt_succ h)
    · intro h; rw [Nat.le_antisymm ht h] at hf; exact hf

def fill (n : E) (a : Plan Fraction) : Plan Fraction := fun b =>
  let c := a b
  ⟨n, c.out, fun j r => dispatch j c.size (c.emit j r) (flat (.lit false) r)⟩

theorem fill_models {n : E} {N : Nat} (hn : val z i n = N)
    (ha : Models z i (FractionOK z i) a p) :
    Models z i (FractionOK z i) (fill n a) (fun b =>
      ⟨N, fun j => if j < (p b).size then (p b).gate j else .lit false, (p b).out⟩) := by
  intro b
  refine ⟨hn, (ha b).out, ?_⟩
  intro j r hi _
  change (dispatch j (a b).size _ _).Spec z i (if val z i j < (p (val z i b)).size then
    (p (val z i b)).gate (val z i j) else .lit false)
  apply dispatch_spec
  · intro hj
    rw [(ha b).size] at hj
    rw [ite_eq_left hj]
    exact (ha b).gate j r hi hj
  · intro hj
    rw [(ha b).size] at hj
    rw [ite_eq_right (Nat.not_lt.mpr hj)]
    exact flat_spec _ hi

#print axioms pick_models
#print axioms fill_models
end CCV.TermCursor
