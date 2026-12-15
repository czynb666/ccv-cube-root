import CCV.Defect.Evaluator

namespace CCV.Defect

def expBits (m h : Nat) := (D m h - 1).log2 + 1 + 1

def pack (B h : Nat) (x : Rat) : Nat × Nat := ((sigExp x + h).toNat, sigMant B x)

def unpack (B h : Nat) (w : Nat × Nat) : Rat :=
  (w.2 : Rat) * (sigPow ((w.1 : Int) - h) / (2 : Rat)^(B-1))

def readWord (B h : Nat) (w : Nat × Nat) : Bool :=
  decide (h < w.1 ∨ (w.1 = h ∧ 2^(B-1) < w.2))

variable {m h j B v : Nat} {x : Rat} {G : Net}

theorem Stored.exact (hs : Stored B j x) (hb : 1 ≤ B) (hx : 0 < x) :
    truncSig B x = x := by
  obtain ⟨e, n, _, _, hn, hn', eq⟩ := hs
  let u := sigPow e / (2 : Rat)^(B-1)
  have hu : 0 < u := Rat.mul_pos (sigPow_pos _) (Rat.inv_pos.mpr (Rat.pow_pos (by decide)))
  have he : (2 : Rat)^(B-1) * u = sigPow e := by
    rw [Rat.mul_comm]; exact Rat.div_mul_cancel (Rat.ne_of_gt (Rat.pow_pos (by decide)))
  have hl := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hn) (Rat.le_of_lt hu)
  have hh := Rat.mul_lt_mul_of_pos_right (Rat.natCast_lt_natCast.mpr hn') hu
  rw [Rat.natCast_pow, Rat.natCast_ofNat, he] at hl
  rw [Rat.natCast_pow, Rat.natCast_ofNat, show (2 : Rat)^B = 2^(B-1)*2 by
    rw [← Rat.pow_succ, Nat.sub_add_cancel hb], Rat.mul_comm _ 2, Rat.mul_assoc, he,
    Rat.mul_comm 2, ← sigPow_succ] at hh
  have elo := (sigExp_ge_iff hx e).mpr (by rw [eq]; exact hl)
  have ehi : ¬ e+1 ≤ sigExp x := by
    intro hle
    have ht := (sigExp_ge_iff hx _).mp hle
    rw [eq] at ht
    exact Rat.not_le.mpr hh ht
  have hn0 : x = (n : Rat) * sigUnit B x := by
    rw [sigUnit, show sigExp x = e by omega]; exact eq
  have hmin := (sigMant_ge_iff B hx n).mpr (by rw [← hn0]; exact Rat.le_refl)
  have hmax : sigMant B x < n+1 := by
    apply (sigMant_lt_iff B hx (n+1)).mpr
    rw [Rat.natCast_add, Rat.add_mul, ← hn0, show ((1 : Nat) : Rat) = 1 from rfl, Rat.one_mul]
    have := sigUnit_pos B x
    grind
  rw [truncSig, show sigMant B x = n by omega, ← hn0]

theorem pack_size (hx : InRange j x) (hj : j ≤ h) (m : Nat) :
    (pack (bits m h) h x).1 < 2^expBits m h ∧ (pack (bits m h) h x).2 < 2^bits m h := by
  refine ⟨?_, (sigMant_bounds (bits_pos m h) hx.pos).2⟩
  have hh := (sigExp_bounds hx.1 hx.2).2
  have hd := (bits_ceil_spec m h _).mp (Nat.le_refl _)
  have : h < D m h := by unfold D; omega
  rw [expBits, Nat.pow_succ]
  change (sigExp x + h).toNat < _
  omega

theorem unpack_pack (hs : Stored B j x) (hx : InRange j x) (hb : 1 ≤ B) (hj : j ≤ h) :
    unpack B h (pack B h x) = x := by
  have lo := (sigExp_bounds hx.1 hx.2).1
  simp only [unpack, pack, Int.toNat_of_nonneg (show 0 ≤ sigExp x + h by omega),
    Int.add_sub_cancel]
  exact hs.exact hb hx.pos

theorem readWord_pack (hs : Stored B j x) (hx : InRange j x) (hb : 1 ≤ B) (hj : j ≤ h) :
    readWord B h (pack B h x) = decide (1 < x) := by
  have lo := (sigExp_bounds hx.1 hx.2).1
  have ez : sigPow 0 = 1 := by decide +kernel
  have ht : 1 < x ↔ 0 < sigExp x ∨ (sigExp x = 0 ∧ 2^(B-1) < sigMant B x) := by
    by_cases hneg : sigExp x < 0
    · have hs' := sigPow_mono (show sigExp x + 1 ≤ 0 by omega)
      rw [ez] at hs'
      have he : ¬ 1 < x := fun h => Rat.not_le.mpr (sigExp_spec hx.pos).2
        (Rat.le_trans hs' (Rat.le_of_lt h))
      exact ⟨fun h => (he h).elim, fun h => by omega⟩
    by_cases hpos : 0 < sigExp x
    · have hs' := sigPow_lt hpos
      rw [ez] at hs'
      exact ⟨fun _ => Or.inl hpos, fun _ => Rat.not_le.mp fun h =>
        Rat.not_le.mpr hs' (Rat.le_trans (sigExp_spec hx.pos).1 h)⟩
    have hzero : sigExp x = 0 := by omega
    have cmp := Rat.mul_lt_mul_right (a := (2 : Rat)^(B-1)) (b := (sigMant B x : Rat))
      (sigUnit_pos B x)
    rw [sigUnit_scale, hzero, ez, show (sigMant B x : Rat) * sigUnit B x = x from hs.exact hb hx.pos,
      ← Rat.natCast_ofNat (a := 2), ← Rat.natCast_pow, Rat.natCast_lt_natCast] at cmp
    exact cmp.trans ⟨fun h => Or.inr ⟨hzero, h⟩, fun h => (h.resolve_left hpos).2⟩
  simp only [readWord, pack]
  congr 1
  apply propext
  rw [ht]
  omega

theorem stage_pack (hg : Ordered G m) (hv : v < m) (hj : j ≤ h) :
    let B := bits m h
    let x := stage G m h j v
    let w := pack B h x
    w.1 < 2^expBits m h ∧ w.2 < 2^B ∧ unpack B h w = x ∧ readWord B h w = decide (1 < x) := by
  have hw : InRange j (stage G m h j v) :=
    run_window hg (taylor_pointwise hg _) (bits_pos m h) (tau_bits_le m h) j hv
  have hs := stage_stored hg h j hv
  have sz := pack_size hw hj m
  exact ⟨sz.1, sz.2, unpack_pack hs hw (bits_pos m h) hj, readWord_pack hs hw (bits_pos m h) hj⟩

theorem packed_readout (hg : Ordered G m) (h : Nat) (hv : v < m) {bit : Bool}
    (gap : if bit then 4 < exactAt G h m v else exactAt G h m v < 1 / 4) :
    readWord (bits m h) h (pack (bits m h) h (approx G m h v)) = bit :=
  (stage_pack hg hv (Nat.le_refl h)).2.2.2.trans (scalar_readout hg h hv gap)

#print axioms Stored.exact
#print axioms stage_pack
#print axioms packed_readout

end CCV.Defect
