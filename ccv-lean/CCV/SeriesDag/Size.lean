import CCV.SeriesDag.Tape
import CCV.SeriesDag.Ports
import CCV.Mantissa.Size

namespace CCV.SeriesDag
open Sharing Series

variable {B W n m h base : Nat → Nat}

theorem rounds_short (hn : Poly n) : Short (fun i => rounds (n i)) := by
  apply Poly.of_le hn.bits
  intro i
  exact Nat.pow_le_pow_right (by decide)
    ((rounds_spec _ _).mpr (Nat.le_of_lt Nat.lt_log2_self))

theorem width_polynomial (hb : Poly B) (hm : Poly m) : Poly (fun i => width (B i) (m i)) := by
  have hf := ((hb.add (Poly.const 3)).mul hb).mul hm
  have he := (rounds_short hm).poly.add (hb.twice.add (Poly.const 4))
  exact (hf.add he).add (Poly.const 2)

theorem zsumN_poly (hw : Poly W) (hn : Poly n) : Poly (fun i => zsumN (W i) (n i)) :=
  hw.sum (rounds_short hw) (rounds_short hn)

theorem zdotN_poly (hw : Poly W) (hn : Poly n) : Poly (fun i => zdotN (W i) (n i)) :=
  hw.signedDot hn (rounds_short (hw.twice.add (rounds_short hn).poly)) (rounds_short hn)

theorem geomN_poly (hb : Poly B) (hm : Poly m) : Poly (fun i => geomN (B i) (m i)) := by
  have hw := width_polynomial hb hm
  have ha := rounds_short hw
  have hp := hw.selects.add (hw.selects.add (hw.selects.add hw.selects))
  have row := hw.resized.add ((hw.minus ha).add (hm.mul hp))
  have init := hw.add (hw.add (hw.add (hm.mul row)))
  have dot := zdotN_poly hw hm
  have cell := dot.add (dot.add (hw.resized.add (hw.adder ha)))
  exact init.add ((rounds_short hm).poly.mul (hm.mul (hm.mul cell)))

theorem tableN_poly (hb : Poly B) (hm : Poly m) : Poly (fun i => tableN (B i) (m i)) := by
  have hw := width_polynomial hb hm
  have masked := (zdotN_poly hw hb).add hw.selects
  have inv := (hm.mul masked).add ((zsumN_poly hw hm).add (hw.minus (rounds_short hw)))
  have row := inv.add (hw.selects.add hw.selects)
  have rhs := hw.add (hw.add (hw.add (hm.mul row)))
  exact hw.add (hb.mul (rhs.add (hm.mul (zdotN_poly hw hm))))

theorem substN_poly (hb : Poly B) (hm : Poly m) : Poly (fun i => substN (B i) (m i)) := by
  have hw := width_polynomial hb hm
  have hk := hb.add (Poly.const 1)
  exact hm.mul ((hk.mul hw.resized).add (zsumN_poly hw hk))

theorem evalN_poly (hb : Poly B) (hm : Poly m) : Poly (fun i => evalN (B i) (m i)) :=
  (geomN_poly hb hm).add ((tableN_poly hb hm).add (substN_poly hb hm))

theorem layoutBits_poly (hm : Poly m) : Poly (fun i => layoutBits (m i)) := by
  have hr := (rounds_short hm).poly
  exact hm.mul (((Poly.const 2).add hr).add hr)

theorem decodeN_poly (hm : Poly m) : Poly (fun i => decodeN (m i)) := by
  have hs := (((Poly.const 2).add hm).add hm).add hm
  have hh := (rounds_short (rounds_short hm).poly).add (Short.const 3)
  exact hm.mul (hs.mul hh.slots)

theorem binaryN_poly (hb : Poly B) (hm : Poly m) : Poly (fun i => binaryN (B i) (m i)) :=
  (decodeN_poly hm).add (evalN_poly hb hm)

theorem tape_size (B m : Nat) : (tapeDag B m).size = tapeBits B m + binaryN B m :=
  (tape_built B m).size

/-- Polynomial in any common family parameter, including the input prefix. -/
theorem tapeDag_poly (hb : Poly B) (hm : Poly m) : Poly (fun i => (tapeDag (B i) (m i)).size) := by
  simp only [tape_size]
  exact ((layoutBits_poly hm).add (hm.mul hb)).add (binaryN_poly hb hm)

theorem portsN_poly (hx : Poly base) (hm : Poly m) (hh : Poly h) :
    Poly (fun i => base i + Mantissa.circuitN (m i) (h i)
      (sourceCost (base i) (m i) (Defect.bits (m i) (h i)))) :=
  hx.add (Mantissa.circuitN_poly hm hh ((hx.add (Poly.const 2)).add
    (evalN_poly (Mantissa.bits_poly hm hh) hm)))

#print axioms zdotN_poly
#print axioms evalN_poly
#print axioms tape_size
#print axioms tapeDag_poly
#print axioms portsN_poly

end CCV.SeriesDag
