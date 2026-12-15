import CCV.MixedTail.Build
import CCV.MixedDag.Compile

namespace CCV.MixedTail
open Sharing MixedSeries MixedDag MixedClear
open Series (IVec)

variable {m L b p w s h d N : Nat} {a : Bus} {zs os : Lines} {z old : IVec}

theorem advance_then {α : Type} {v : Trace} {ρ : Env} {next : Lines → Build α} {P : α → Prop}
    (hd : 0 < d) (ha : U v ρ s h (width (L*m) b) a d)
    (hz : ZVec v ρ s h (width (L*m) b) (L*m) zs z) (ho : ZVec v ρ s h w m os old)
    (k : ∀ r, ZVec v ρ (s+advanceN m L b p w) (h+advanceD m L b p w) (outWidth m L b p w) m r
      (advance m L d (2^p) z old) → Spec v (s+advanceN m L b p w) (next r) N P) :
    Spec v s (seqB (advanceB m L b p w a zs os) next) (advanceN m L b p w + N) P :=
  Spec.seq (advance_spec hd ha hz ho) k

/-- Numerical interface on a physical prefix. `Built` includes the identity
    of every appended gate with the allocated one, with no repairs. -/
theorem compile_advance {D : Replay.Dag} {xs : List Bool}
    (hd : 0 < d) (ha : DivBus D (width (L*m) b) h a)
    (he : busValue D xs (width (L*m) b) a = d)
    (hz : VecAt D xs h (width (L*m) b) (L*m) zs z) (ho : VecAt D xs h w m os old) :
    let f := advanceB m L b p w a zs os
    Mantissa.Built D f (advanceN m L b p w) ∧
      VecAt (compile D f) xs (h+advanceD m L b p w) (outWidth m L b p w) m
        (ports m L b p w D.size) (advance m L d (2^p) z old) := by
  intro f
  rw [← advanceB_out m L b p w a zs os D.size]
  exact compile_lines (f := f) (advance_spec hd ⟨_, (ha.rep xs).extend (f D.size), he⟩
    (hz.extend (f D.size)) (ho.extend (f D.size)))

#print axioms advance_then
#print axioms compile_advance

end CCV.MixedTail
