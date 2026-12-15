import CCV.Sharing.Poly
import CCV.Sharing.TreeWideDefs
import CCV.Sharing.DivSize

namespace CCV.Sharing
open Words Words.Bits

variable {H h t w n k : Nat → Nat}

theorem Short.prefix (hs : Short H) (c : Nat) : Short (fun i => 2*H i+c) := by
  simp only [Nat.two_mul]
  exact (hs.add hs).add (Short.const c)

theorem Poly.twice (hw : Poly w) : Poly (fun i => 2*w i) := (Poly.const 2).mul hw

theorem Poly.resized (hw : Poly w) : Poly (fun i => lowN (w i)) := hw.mul (Poly.const (slots 0))

theorem Poly.selects (hw : Poly w) : Poly (fun i => chooseN (w i)) := hw.mul (Poly.const (slots 3))

theorem Poly.adder (hw : Poly w) (hs : Short H) : Poly (fun i => addN (H i) (w i)) :=
  hw.mul (hs.prefix 4).slots

theorem Poly.minus (hw : Poly w) (hs : Short H) : Poly (fun i => subN (H i) (w i)) :=
  hw.mul (hs.prefix 5).slots

theorem Poly.tree (hw : Poly w) (ht : Short t) : Poly (fun i => wordTreeN (t i) (w i)) :=
  (Poly.sub ht (fun _ => 1)).mul hw

theorem Poly.sum (hw : Poly w) (hs : Short H) (ht : Short t) :
    Poly (fun i => sumTreeN (H i) (t i) (w i)) :=
  (Poly.const 1).add ((hw.adder hs).tree ht)

theorem Poly.product (hw : Poly w) (hs : Short H) (hh : Short h) :
    Poly (fun i => mulWordN (H i) (h i) (w i)) :=
  (hw.mul ((Poly.const 1).add hw)).add (hw.twice.sum hs hh)

theorem Poly.dot (hw : Poly w) (hn : Poly n) (hs : Short H) (hh : Short h) (ht : Short t) :
    Poly (fun i => dotWordN (H i) (h i) (t i) (w i) (n i)) :=
  (hn.mul (hw.product hs hh)).add ((hw.twice.add ht.poly).sum hs ht)

theorem Poly.products (hw : Poly w) (hs : Short H) (hh : Short h) (ht : Short t) :
    Poly (fun i => prodTreeN (H i) (h i) (t i) (w i)) :=
  (Poly.const 2).add ((hw.product hs hh).tree ht)

theorem Poly.scale (hw : Poly w) : Poly (fun i => scalePowerN (w i)) := by
  have a := ((Poly.const 4).mul hw).add (Poly.const 1)
  have hs := a.twice.bits
  exact a.products hs hs hs

theorem Poly.ladder (hw : Poly w) (hs : Short H) (hk : Poly k) :
    Poly (fun i => ladderN (H i) (w i) (k i)) := by
  have hm := hw.product hs hs
  exact hw.resized.add (hk.mul (hm.add (hw.resized.add ((hw.adder hs).add hm))))

theorem Poly.floorStep (hw : Poly w) (hs : Short H) (hk : Poly k) :
    Poly (fun i => fixedN (H i) (w i) (k i)) := by
  have hm := hw.product hs hs
  have a := hw.resized.add ((hw.minus hs).add ((hw.ladder hs hk).add (hm.add hw.resized)))
  have b := (hw.resized.add (hw.adder hs)).add (hm.add ((hs.prefix 4).slots.add hw.selects))
  exact a.add b

theorem Poly.divWidth (hw : Poly w) : Poly (fun i => divBits (w i)) :=
  ((hw.mul hw.twice).add hw).add (Poly.const 2)

theorem Poly.division (hw : Poly w) : Poly (fun i => divideN (w i)) := by
  have r := hw.bits
  have hs := r.prefix 4
  have m := hw.divWidth
  have lead := (hw.mul m.resized).add ((hw.mul (hs.prefix 4).slots).add (Poly.const (zeroN 1)))
  have branch := (Poly.const (slots 2)).add (m.selects.add (m.floorStep hs r.poly))
  have quotient := lead.add ((hw.mul branch).add (m.selects.tree r))
  exact m.resized.add (m.resized.add quotient)

theorem Poly.rounding (hw : Poly w) : Poly (fun i => nearestN (w i)) := by
  have hs := hw.bits.prefix 4
  have m := hw.divWidth
  have a := m.adder hs
  have s := (m.resized.add a).add m.selects
  exact hw.division.add ((m.product hs hs).add ((m.minus hs).add (a.add ((hs.prefix 4).slots.add s))))

/-- The bounds refer to allocated addresses including the original inputs. -/
theorem Poly.nearestDag (hw : Poly w) (hn : Poly n) (x y : Nat → Bus) :
    Poly (fun i => (fromInputs (n i) (nearestB (w i) (x i) (y i))).size) := by
  change Poly (fun i => n i + (nearestB (w i) (x i) (y i) (n i)).size)
  simp only [nearestB_size]
  exact hn.add hw.rounding

theorem Poly.dotDag (hw : Poly w) (hn : Poly n) (hs : Short H) (hh : Short h) (ht : Short t)
    (hk : Poly k) (x y : Nat → Nat → Bus) :
    Poly (fun i => (fromInputs (k i)
      (dotWordB (H i) (h i) (t i) (w i) (n i) (x i) (y i))).size) := by
  change Poly (fun i => k i + (dotWordB (H i) (h i) (t i) (w i) (n i) (x i) (y i) (k i)).size)
  simp only [dotWordB_size]
  exact hk.add (hw.dot hn hs hh ht)

theorem Poly.powerDag (hw : Poly w) (c : Nat → Bool) :
    Poly (fun i => (fromInputs 0 (scalePowerB (w i) (c i))).size) := by
  change Poly (fun i => 0 + (scalePowerB (w i) (c i) 0).size)
  simp only [scalePowerB_size, Nat.zero_add]
  exact hw.scale

#print axioms Poly.adder
#print axioms Poly.dotDag
#print axioms Poly.powerDag
#print axioms Poly.ladder
#print axioms Poly.division
#print axioms Poly.nearestDag

end CCV.Sharing
