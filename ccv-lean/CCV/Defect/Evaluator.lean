import CCV.Defect.FromRatio
import CCV.Defect.Range
import CCV.Defect.Size

namespace CCV.Defect

/-- Concrete value after `j` rounds at the fixed precision for `(m,h)`. -/
def stage (G : Net) (m h j : Nat) : Values :=
  run G (bits m h) (taylor G m (bits m h)) j

def approx (G : Net) (m h : Nat) : Values := stage G m h h

structure Accuracy (m h : Nat) (x y : Rat) : Prop where
  exactPositive : 0 < x
  positive : 0 < y
  stored : Stored (bits m h) h y
  relative : E (delta m h) x y
  ratios : x / y < 1 + 1 / (D m h : Rat)^2 ∧ y / x < 1 + 1 / (D m h : Rat)^2

variable {m h v : Nat} {G : Net} {x y : Rat}

/-- The implementation-independent R3 theorem. -/
theorem Pointwise.accuracy {P : Values → Values} (hp : Pointwise G m (bits m h) P)
    (hg : Ordered G m) (hv : v < m) :
    Accuracy m h (exactAt G h m v) (run G (bits m h) P h v) := by
  have px := exact_pos hg h v hv
  have py := run_pos hg hp (bits_pos m h) (tau_bits_le m h) h v hv
  have he : E (delta m h) (exactAt G h m v) (run G (bits m h) P h v) :=
    run_global hg hp (bits_pos m h) (tau_bits_le m h) h hv
  exact ⟨px, py, run_stored hg hp (bits_pos m h) (tau_bits_le m h) h hv,
    he, ratios_of_E_delta px py he⟩

theorem stage_pos (hg : Ordered G m) (h j : Nat) : Positive (stage G m h j) m :=
  run_pos hg (taylor_pointwise hg _) (bits_pos m h) (tau_bits_le m h) j

theorem stage_stored (hg : Ordered G m) (h j : Nat) (hv : v < m) :
    Stored (bits m h) j (stage G m h j v) :=
  run_stored hg (taylor_pointwise hg _) (bits_pos m h) (tau_bits_le m h) j hv

theorem stage_local (hg : Ordered G m) (h j : Nat) (hv : v < m) :
    E ((j : Rat) * (18 * tau (bits m h))) (localRatio G j (stage G m h j) v) 1 :=
  run_local hg (taylor_pointwise hg _) (bits_pos m h) (tau_bits_le m h) j hv

/-- The coefficient recurrence discharges `Pointwise`; no approximation
hypothesis, loss assumption, or external value table is needed here. -/
theorem scalar_accuracy (hg : Ordered G m) (h : Nat) (hv : v < m) :
    Accuracy m h (exactAt G h m v) (approx G m h v) :=
  (taylor_pointwise hg (bits m h)).accuracy hg hv

theorem Accuracy.separated (a : Accuracy m h x y) :
    (4 < x → 1 < y) ∧ (x < 1 / 4 → y < 1) :=
  ⟨high_of_E_delta a.relative, low_of_E_delta a.relative⟩

theorem scalar_readout (hg : Ordered G m) (h : Nat) (hv : v < m) {bit : Bool}
    (gap : if bit then 4 < exactAt G h m v else exactAt G h m v < 1 / 4) :
    decide (1 < approx G m h v) = bit := by
  have s := (scalar_accuracy hg h hv).separated
  cases bit with
  | true => exact decide_eq_true (s.1 gap)
  | false =>
    apply decide_eq_false
    exact fun hgt => Rat.not_le.mpr (s.2 gap) (Rat.le_of_lt hgt)

#print axioms approx
#print axioms Pointwise.accuracy
#print axioms stage_pos
#print axioms stage_stored
#print axioms stage_local
#print axioms scalar_accuracy
#print axioms scalar_readout

end CCV.Defect
