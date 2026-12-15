import CCV.Capacity.Grid
import CCV.Capacity.Powers

namespace CCV.Capacity

variable {M t s c : Nat}

theorem cut_spec (hM : 8 ≤ M) (hs : s ≤ 5) :
    Fits M t s (cut M t s) ∧ ¬ Fits M t s (cut M t s + 1) ∧ cut M t s < 2*M :=
  cut_spec_of t hs (pow_two_gt hM)

theorem cut_greatest (hM : 8 ≤ M) (hs : s ≤ 5) (hf : Fits M t s c) : c ≤ cut M t s :=
  cut_greatest_of hs (pow_two_gt hM) hf

#print axioms cut_spec
#print axioms cut_greatest

end CCV.Capacity
