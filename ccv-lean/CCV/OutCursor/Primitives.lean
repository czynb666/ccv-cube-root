import CCV.BuildCursor.Series
import CCV.MuxCursor.Bit

namespace CCV.OutCursor
open BuildCursor IndexExpr
open Sharing (Build Bus pureB seqB signWire)

variable {z i : Nat} {a d : Plan Wire} {p : Build Bus} {u v : E}

def number (w c : E) : Plan Wire := straight w linear fun _ j =>
  .branch (TreeCursor.Twig.digit c j) 1 (.lit false) (.lit true)

theorem number_models (w c : E) : Models z i (BusOK z i) (number w c)
    (SeriesDag.zlitB (val z i w) (val z i c)) := by
  apply straight_models
  · exact fun _ => (Nat.mul_one _).symm
  · intro b t
    change wireVal z i (linear b) t = val z i b + t*1 + 0
    rw [linear_ok b z i t, Nat.mul_one, Nat.add_zero]
  · intro b j hj
    change val z i j < val z i w * 1 at hj
    rw [Nat.mul_one] at hj
    change _ = Sharing.padGate 0
      (.lit (((val z i c : Int) % Series.radix (val z i w)).toNat.testBit (val z i j / 1)))
      (val z i j % 1)
    rw [Nat.div_one, Nat.mod_one, Series.radix, ← Int.natCast_emod, Int.toNat_natCast,
      Nat.testBit_mod_two_pow, GateExpr.eval, TreeCursor.Twig.eval_digit, MuxCursor.Bit.digit_testBit]
    simp only [decide_eq_true hj, Bool.true_and]
    cases (val z i c).testBit (val z i j) <;> rfl

/-- Copy the original trailing false gates. Allocation is the prescribed
    stride, so it never depends on which subterm was selected. -/
def padded (N : Nat) (p : Build Bus) : Build Bus := fun b =>
  let q := p b
  ⟨q.size + (N-q.size), fun j => if j < q.size then q.gate j else .lit false, q.out⟩

def fill (n : E) (a : Plan Wire) : Plan Wire := fun b =>
  let c := a b
  ⟨n, c.out, fun j r => dispatch j c.size (c.emit j r) (flat (.lit false) r)⟩

theorem fill_models {n : E} {N : Nat} (h : val z i n = N)
    (hs : ∀ b, (padded N p b).size = N) (ha : Models z i (BusOK z i) a p) :
    Models z i (BusOK z i) (fill n a) (padded N p) := by
  intro b
  refine ⟨h.trans (hs _).symm, (ha b).out, ?_⟩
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

def extend (w : E) (a : Plan Wire) := chain a fun x => skip (signPad w 0 x)

theorem extend_models {w : E} {W : Nat} (hw : val z i w = W) (ha : Models z i (BusOK z i) a p) :
    Models z i (BusOK z i) (extend w a) (seqB p fun x => pureB (signWire W 0 x)) := by
  subst W
  exact ha.chain fun _ _ hx => skip_models (signPad_ok w 0 hx)

def branch (u v : E) (a d : Plan Wire) : Plan Wire := fun b =>
  ⟨.iteLt u v (a b).size (d b).size, .iteLt u.wk v.wk (a b).out (d b).out,
    fun j r => dispatch u v ((a b).emit j r) ((d b).emit j r)⟩

theorem branch_models (hl : val z i u < val z i v → Models z i (BusOK z i) a p)
    (hr : val z i v ≤ val z i u → Models z i (BusOK z i) d p) :
    Models z i (BusOK z i) (branch u v a d) p := by
  intro b
  refine ⟨?_, ?_, fun j r hi hj => dispatch_spec (fun h => (hl h b).gate j r hi hj)
    (fun h => (hr h b).gate j r hi hj)⟩
  · change (if val z i u < val z i v then val z i (a b).size else val z i (d b).size) = _
    split
    · exact (hl ‹_› b).size
    · exact (hr (Nat.le_of_not_lt ‹_›) b).size
  · intro t
    change (if wireVal z i u.wk t < wireVal z i v.wk t then wireVal z i (a b).out t
      else wireVal z i (d b).out t) = _
    rw [wk, wk]
    split
    · exact (hl ‹_› b).out t
    · exact (hr (Nat.le_of_not_lt ‹_›) b).out t

#print axioms number_models
#print axioms fill_models
#print axioms branch_models
end CCV.OutCursor
