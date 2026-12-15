import CCV.Spin.ConePorts

namespace CCV.Spin.Cone

open CCV.Four CCV.Model

variable {n : Nat} {u v : Wire n}

theorem lower_C (hn : 2 ≤ n) (u v : Wire n) :
    wireC (u.lower v) = compress (proj (u.tag.meet v.tag)) (add (wireC u) (wireC v)) := by
  rw [← (Wire.fork_tags u v).1]; exact fork_meet hn u.pos v.pos

theorem lower_D (hn : 3 ≤ n) (hu : u.Valid) (hv : v.Valid) :
    wireD (u.lower v) = parallel (wireD u) (wireD v) := fork_span_dual hn hu.neg hv.neg

theorem upper_C (hn : 3 ≤ n) (hu : u.Valid) (hv : v.Valid) :
    wireC (u.upper v) = parallel (wireC u) (wireC v) := fork_span hn hu.pos hv.pos

theorem upper_D (hn : 2 ≤ n) (hu : u.Valid) (hv : v.Valid) :
    wireD (u.upper v) =
      compress (sub (scalar 1) (proj (u.tag.join v.tag))) (add (wireD u) (wireD v)) := by
  have e : (u.neg.fork v.neg).1.tag = (u.tag.join v.tag).dual := by
    rw [(Dir.fork_tags u.neg v.neg).1, hu.paired, hv.paired, Plane.dual_join]; rfl
  rw [← proj_dual, ← e]; exact fork_meet_dual hn u.neg v.neg

/-- Both outputs are computed by coordinate operations, including the support
    inverse on singular inputs. Losses are read back from the resulting matrices. -/
theorem four (hn : 3 ≤ n) (hu : u.Valid) (hv : v.Valid) :
    Conserved (losses u.tag (wireC u) (wireD u) ++ losses v.tag (wireC v) (wireD v))
      (losses (u.tag.meet v.tag)
          (compress (proj (u.tag.meet v.tag)) (add (wireC u) (wireC v)))
          (parallel (wireD u) (wireD v)) ++
       losses (u.tag.join v.tag)
          (parallel (wireC u) (wireC v))
          (compress (sub (scalar 1) (proj (u.tag.join v.tag))) (add (wireD u) (wireD v)))) := by
  have h : 2 ≤ n := by omega
  obtain ⟨hm, hj⟩ := Wire.fork_valid hn hu hv
  rw [← lower_C h, ← lower_D hn hu hv, ← upper_C hn hu hv, ← upper_D h hu hv,
    ← (Wire.fork_tags u v).1, ← (Wire.fork_tags u v).2,
    wire_losses h hu, wire_losses h hv, wire_losses h hm, wire_losses h hj]
  exact Wire.four hn hu hv

def chargedLosses (s : Plane n) (A B : Mat n) : List Rat :=
  losses s (add A (proj s)) (add B (scl (sigma n)⁻¹ (sub (scalar 1) (proj s))))

theorem charged_losses (hn : 2 ≤ n) (hu : u.Valid) :
    chargedLosses u.tag (wireC u) (wireD u) = u.correct.losses := by
  rw [chargedLosses, ← correct_C hn, ← correct_D hn hu,
    ← Wire.correct_tag u, wire_losses hn (Wire.correct_spec hn hu).1]

theorem four_correct (hn : 3 ≤ n) (hu : u.Valid) (hv : v.Valid) :
    Capacity.Replacement (losses u.tag (wireC u) (wireD u) ++ losses v.tag (wireC v) (wireD v))
      (chargedLosses (u.tag.meet v.tag)
          (compress (proj (u.tag.meet v.tag)) (add (wireC u) (wireC v)))
          (parallel (wireD u) (wireD v)) ++
       chargedLosses (u.tag.join v.tag)
          (parallel (wireC u) (wireC v))
          (compress (sub (scalar 1) (proj (u.tag.join v.tag))) (add (wireD u) (wireD v)))) := by
  have h : 2 ≤ n := by omega
  obtain ⟨hm, hj⟩ := Wire.fork_valid hn hu hv
  rw [← lower_C h, ← lower_D hn hu hv, ← upper_C hn hu hv, ← upper_D h hu hv,
    ← (Wire.fork_tags u v).1, ← (Wire.fork_tags u v).2,
    wire_losses h hu, wire_losses h hv, charged_losses h hm, charged_losses h hj]
  exact (Wire.fork_replacement hn hu hv).2.2

#print axioms lower_C
#print axioms lower_D
#print axioms upper_C
#print axioms upper_D
#print axioms four
#print axioms four_correct

end CCV.Spin.Cone
