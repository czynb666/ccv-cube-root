import CCV.RowLayout.Base

namespace CCV.RowLayout
open Model Sharing Lift.Scalar

def inputs (w n m : Nat) := n * Encoding.stride w + m

variable {w n m p r : Nat} {ρ σ x : Env} {gs : List BGate} {s : Store Bool}
  {desc ext : List Bool}

theorem decode_append (hw : desc.length = n * Encoding.stride w) (ext : List Bool) :
    Encoding.decodeNet w n (inputEnv (desc ++ ext)) = Encoding.decodeBits w n desc := by
  rw [Encoding.decodeBits, ite_eq_left hw]
  apply Encoding.decodeNet_eq_of_bits
  intro k hk
  rw [inputEnv, List.getElem?_append_left (by omega)]
  rfl

theorem Raw.from_bits (hd : Encoding.decodeBits w n desc = some gs)
    (hx : Encoding.Inputs ext.length gs) (hr : bRun (Encoding.codeInput ext) gs = some s) :
    Raw w n ext.length (inputEnv (desc ++ ext)) (Encoding.codeInput ext) gs := by
  have hw := Encoding.encodeBits_length (Encoding.decodeBits_eq_some_iff.mp hd).2
  rw [(Encoding.decodeBits_eq_some_iff.mp hd).1] at hw
  have hl := (Encoding.bRun_iff_legal _ _).mp ⟨s, hr⟩
  refine ⟨Encoding.parsed_of_legal ((decode_append hw ext).trans hd) hx hl, hl, ?_⟩
  intro i _
  rw [inputEnv, List.getElem?_append_right (by omega), hw, Nat.add_sub_cancel_left]
  rfl

/-- Auxiliary gates may change every bit outside the two input segments. -/
theorem Raw.replace (a : Raw w n m ρ x gs) (h : ∀ i, i < inputs w n m → σ i = ρ i) :
    Raw w n m σ x gs := by
  have he := Encoding.decodeNet_eq_of_bits (w := w) (n := n) (x := σ) (y := ρ)
    (fun i hi => h i (Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)))
  exact ⟨⟨he.trans a.parsed.decoded, a.parsed.bounded⟩, a.legal,
    fun i hi => (h _ (Nat.add_lt_add_left hi _)).trans (a.ext i hi)⟩

theorem Raw.run (a : Raw w n m ρ x gs) : ∃ t, bRun x gs = some t :=
  (Encoding.bRun_iff_legal _ _).mpr a.legal

theorem Raw.row_le (a : Raw w n m ρ x gs) : (net x gs).rows.length ≤ 11*n := by
  simpa only [a.parsed.length] using row_bound x gs

theorem Raw.topo (a : Raw w n m ρ x gs) :
    Series.Topo (11*n) (IntegerValue.program (net x gs).rows) := by
  obtain ⟨_, hr⟩ := a.run
  rw [IntegerValue.program_eq]
  exact Series.layout_topo (IntegerValue.padded (wiring hr).1 a.row_le).ordered

theorem archive (hr : bRun x gs = some s) (p : Nat) :
    ((net x gs).ports.out p).isSome = (s.out p).isSome ∧
    ∀ r, (net x gs).ports.out p = some r → r < (net x gs).rows.length := by
  let U : Lift.Alg lang Unit := ⟨fun _ => (), fun _ _ => (), fun _ _ _ => ()⟩
  have h := ((template x).realize U (bRun_iff_trace.mp hr)).port p
  exact ⟨h.shape, h.bound⟩

theorem Raw.out_lt (a : Raw w n m ρ x gs) (he : (net x gs).ports.out p = some r) :
    r < 11*n := by
  obtain ⟨_, hr⟩ := a.run
  exact Nat.lt_of_lt_of_le ((archive hr p).2 r he) a.row_le

#print axioms Raw.from_bits
#print axioms Raw.topo
#print axioms archive

end CCV.RowLayout
