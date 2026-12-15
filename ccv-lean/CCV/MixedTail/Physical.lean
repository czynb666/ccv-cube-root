import CCV.MixedTail.Compile
import CCV.MixedTail.Connect
import CCV.MixedClear.Compile

namespace CCV.MixedTail
open Sharing MixedSeries MixedDag MixedClear
open MixedBridge (SmallInput codes)

variable {D : Replay.Dag} {xs : List Bool} {m L b p w h : Nat} {R : System Fraction}
  {F : System Rat} {src : System Port} {os : Lines} {old : Series.IVec}

theorem from_answer {pair : Bus × Lines} (hr : Presents (L*m) R F)
    (ha : Answer D xs h m (L*m) b pair R) (ho : VecAt D xs h w m os old) :
    let f := advanceB m L b p w pair.1 pair.2 os
    Mantissa.Built D f (advanceN m L b p w) ∧
      VecAt (compile D f) xs (h+advanceD m L b p w) (outWidth m L b p w) m
        (ports m L b p w D.size) (codes m L (2^p) R old) :=
  compile_advance hr.positive ha.den ha.value ha.vec ho

theorem compile_codes (hb : SmallInput (L*m) b R) (hr : Presents (L*m) R F)
    (hf : Ordered m (L*m) F) (hs : Inputs (dagTrace D xs) (D.eval xs) D.size h (L*m) b src R)
    (ho : VecAt D xs h w m os old) :
    let f := codesB m L b p w src os
    Mantissa.Built D f (codesN m L b p w) ∧
      VecAt (compile D f) xs (h+codesD m L b p w) (outWidth m L b p w) m
        (ports m L b p w (D.size+runN (L*m) b)) (codes m L (2^p) R old) := by
  intro f
  rw [← codesB_out m L b p w src os D.size]
  exact compile_lines (f := f) (codes_spec hb hr hf (hs.extend (f D.size)) (ho.extend (f D.size)))

#print axioms from_answer
#print axioms compile_codes

end CCV.MixedTail
