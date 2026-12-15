import CCV.Encoding.Compile

namespace CCV.Encoding

open Model Words

def tapeSize (w n m : Nat) := n * stride w + m + 2*n

/-- The three segments are independent, including the preceding stage's payload. -/
structure Frame (w n m : Nat) where
  desc : List Bool
  ext : List Bool
  data : List Bool
  desc_len : desc.length = n * stride w
  ext_len : ext.length = m
  data_len : data.length = 2*n

variable {w n m s i u p : Nat} {gs : List BGate} {g : BGate}

def Frame.bits (f : Frame w n m) := f.desc ++ f.ext ++ f.data

theorem Frame.length (f : Frame w n m) : f.bits.length = tapeSize w n m := by
  simp [Frame.bits, tapeSize, f.desc_len, f.ext_len, f.data_len, Nat.add_assoc]

theorem Frame.decode (f : Frame w n m) :
    decodeNet w n (codeInput f.bits) = some gs ↔ decodeBits w n f.desc = some gs := by
  rw [decodeBits, ite_eq_left f.desc_len, decodeNet_iff_bits, decodeNet_iff_bits]
  have h (k : Nat) (hk : k < n * stride w) : codeInput f.bits k = codeInput f.desc k := by
    rw [Frame.bits, codeInput, List.getElem?_append_left (by rw [List.length_append, f.desc_len]; omega),
      List.getElem?_append_left (by rw [f.desc_len]; exact hk)]
    rfl
  constructor
  · rintro ⟨hl, hf, hv⟩
    exact ⟨hl, hf, fun k hk => (hv k hk).trans (h k hk)⟩
  · rintro ⟨hl, hf, hv⟩
    exact ⟨hl, hf, fun k hk => (hv k hk).trans (h k hk).symm⟩

theorem Frame.external (f : Frame w n m) {k : Nat} (hk : k < m) :
    codeInput f.bits (n * stride w + k) = codeInput f.ext k := by
  rw [Frame.bits, codeInput, List.getElem?_append_left
    (by rw [List.length_append, f.desc_len, f.ext_len]; omega),
    List.getElem?_append_right (by rw [f.desc_len]; omega), f.desc_len, Nat.add_sub_cancel_left]
  rfl

theorem Frame.eval_payload (f : Frame w n m) (p : Nat) :
    (payload w n m p).eval (codeInput f.bits) = codeInput f.data p := by
  rw [payload, Expr.eval, codeInput, Frame.bits, List.getElem?_append_right
    (by rw [List.length_append, f.desc_len, f.ext_len]; omega),
    List.length_append, f.desc_len, f.ext_len, Nat.add_sub_cancel_left]
  rfl

def front (w n m s : Nat) : Replay.Dag :=
  Circuit.dag (tapeSize w n m) (11 * height w n m + 17) (packet w n m s)

def acceptPin (w n m : Nat) := Circuit.address (tapeSize w n m) (11 * height w n m + 17) 0

theorem front_size (w n m s : Nat) :
    (front w n m s).inputs = tapeSize w n m ∧
    (front w n m s).size = tapeSize w n m + (n * (5 + 4*n) + 2) * (2^(11 * height w n m + 18) - 1) ∧
    (front w n m s).size ≤ tapeSize w n m + (n * (5 + 4*n) + 2) * (8 * scale w n m)^11 := by
  refine ⟨rfl, ?_⟩
  rw [front, Circuit.dag_size, packet_length, Sharing.slots]
  refine ⟨rfl, Nat.add_le_add_left (Nat.mul_le_mul_left _ ?_) _⟩
  have hp : scale w n m ≠ 0 := by unfold scale; omega
  have hb : 2 ^ (height w n m + 2) ≤ 8 * scale w n m := by
    rw [height, Nat.pow_add, Nat.pow_succ]
    have := Nat.log2_self_le hp
    omega
  refine Nat.le_trans (Nat.sub_le _ _) ?_
  calc
    _ ≤ 2 ^ ((height w n m + 2) * 11) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ _ := by rw [Nat.pow_mul]; exact Nat.pow_le_pow_left hb _

theorem front_accept (w n m s : Nat) :
    acceptPin w n m < (front w n m s).size ∧
    (front w n m s).depth (acceptPin w n m) ≤ 11 * height w n m + 18 ∧
    ∀ f : Frame w n m, (front w n m s).eval f.bits (acceptPin w n m) = true ↔
      ∃ gs, decodeBits w n f.desc = some gs ∧ Inputs m gs ∧ gs.countP BGate.isCmp ≤ s ∧
        ∃ t, bRun (codeInput f.ext) gs = some t := by
  have head : (packet w n m s)[0]? = some (accept w n m s) := rfl
  have hv := Circuit.output_spec (packet_depth w n m s) head
    (show ([] : List Bool).length ≤ tapeSize w n m from Nat.zero_le _)
  refine ⟨hv.1, hv.2.1, fun f => ?_⟩
  unfold front acceptPin
  rw [(Circuit.output_spec (packet_depth w n m s) head (Nat.le_of_eq f.length)).2.2,
    eval_accept _ _ _ _ _ (codeInput f.ext)]
  simp only [f.decode]

theorem front_row_pin {e : Expr} (s : Nat) (hi : i < n) (he : e ∈ rowPacket w n m i) :
    ∃ q, q < (front w n m s).size ∧ (front w n m s).depth q ≤ 11 * height w n m + 18 ∧
      ∀ f : Frame w n m, (front w n m s).eval f.bits q = e.eval (codeInput f.bits) := by
  have hm : e ∈ packet w n m s := List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, he⟩))
  obtain ⟨q, hq, hd, hv⟩ := Circuit.output_mem (packet_depth w n m s) hm (tapeSize w n m)
  exact ⟨q, hq, hd, fun f => hv _ (Nat.le_of_eq f.length)⟩

theorem Frame.parsed (f : Frame w n m) (hd : decodeBits w n f.desc = some gs)
    (h : (front w n m s).eval f.bits (acceptPin w n m) = true) :
    Parsed w n m (codeInput f.bits) gs := by
  obtain ⟨ys, hy, ha, _, hr⟩ := ((front_accept w n m s).2.2 f).mp h
  obtain rfl := Option.some.inj (hy.symm.trans hd)
  exact parsed_of_legal (f.decode.mpr hy) ha ((bRun_iff_legal _ _).mp hr)

/-- A row may fail even when it has a valid tag and all addresses are in range. -/
theorem front_row (w m s : Nat) (hi : i < n) :
    ∃ q, q < (front w n m s).size ∧ (front w n m s).depth q ≤ 11 * height w n m + 18 ∧
      ∀ (f : Frame w n m) (gs : List BGate) (g : BGate),
        Parsed w n m (codeInput f.bits) gs → gs[i]? = some g →
        ((front w n m s).eval f.bits q = true ↔
          g.refs.Nodup ∧ ∀ p ∈ g.refs, Available gs i p) := by
  have he : rowTest w n m i ∈ rowPacket w n m i := by simp [rowPacket]
  obtain ⟨q, hq, hdepth, hv⟩ := front_row_pin s hi he
  refine ⟨q, hq, hdepth, ?_⟩
  intro f gs g a e
  rw [hv f, a.eval_rowTest e]

theorem front_route (w m s : Nat) (hi : i < n) (hu : u < 2) :
    ∃ q, q < (front w n m s).size ∧ (front w n m s).depth q ≤ 11 * height w n m + 18 ∧
      ∀ (f : Frame w n m) (gs : List BGate) (g : BGate) (p : Nat),
        (front w n m s).eval f.bits (acceptPin w n m) = true →
        decodeBits w n f.desc = some gs → gs[i]? = some g → g.refs[u]? = some p →
        (front w n m s).eval f.bits q = codeInput f.data p := by
  have he : route w n m i u (payload w n m) ∈ rowPacket w n m i := by
    rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> simp [rowPacket]
  obtain ⟨q, hq, hdepth, hv⟩ := front_row_pin s hi he
  refine ⟨q, hq, hdepth, ?_⟩
  intro f gs g p h hd e ep
  rw [hv f, (f.parsed hd h).eval_route e ep, f.eval_payload]

theorem front_load (w m s : Nat) (hi : i < n) :
    ∃ q, q < (front w n m s).size ∧ (front w n m s).depth q ≤ 11 * height w n m + 18 ∧
      ∀ (f : Frame w n m) (gs : List BGate) (k : Nat),
        (front w n m s).eval f.bits (acceptPin w n m) = true →
        decodeBits w n f.desc = some gs → gs[i]? = some (BGate.input k) →
        (front w n m s).eval f.bits q = codeInput f.ext k := by
  have he : loadBit w n m i ∈ rowPacket w n m i := by simp [rowPacket]
  obtain ⟨q, hq, hdepth, hv⟩ := front_row_pin s hi he
  refine ⟨q, hq, hdepth, ?_⟩
  intro f gs k h hd e
  have a := f.parsed hd h
  rw [hv f, a.eval_loadBit e, f.external (a.inputs _ _ e)]

#print axioms front_size
#print axioms front_accept
#print axioms front_row
#print axioms front_route
#print axioms front_load

end CCV.Encoding
