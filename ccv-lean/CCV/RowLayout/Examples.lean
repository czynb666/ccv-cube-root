import CCV.RowLayout.Readout

namespace CCV.RowLayout.Examples
open Model Encoding Lift.Scalar

def records (swap : Bool) : List BGate :=
  [.input 0, .copy 0, .copy 2, .input 1, if swap then .cmp 6 4 else .cmp 4 6,
    .drop 8, .pad, .neg 9]

def expected (swap b : Bool) (rs : Nat → Series.Row) (ps : Nat → Option Nat) :=
  rs 0 = (if b then .plus else .minus) ∧ rs 1 = .minus ∧
  rs 8 = (if swap then .avg 1 0 else .avg 0 1) ∧ rs 13 = .inv 12 ∧
  rs 14 = .minus ∧ rs 87 = .minus ∧
  ps 0 = some 0 ∧ ps 1 = none ∧ ps 2 = some 0 ∧ ps 4 = some 0 ∧
  ps 6 = some 1 ∧ ps 8 = some 7 ∧ ps 9 = some 12 ∧ ps 10 = none ∧
  ps 12 = none ∧ ps 14 = some 13 ∧ ps 15 = none

private theorem semantic (swap b : Bool) :
    let a := net (codeInput [b,false]) (records swap)
    expected swap b (IntegerValue.program a.rows) a.ports.out := by
  cases swap <;> cases b <;> unfold expected <;> repeat' constructor

/-- The very same physical circuit sees both parent orders and both source
    polarities. The output of `drop` is vacant, not the old address it used. -/
theorem changing_tapes (swap : Bool) :
    ∃ desc, encodeBits 4 (records swap) = some desc ∧ ∀ b : Bool,
      let y := (circuit 4 8 2 1).eval (desc ++ [b,false])
      let u := terminal 4 8 2
      y (flag 4 8 2) = true ∧ expected swap b (readRows 8 u y) (readPorts 8 u y) := by
  have ht : Legal (records swap) := (bRun_isSome_iff_legal (fun _ => false) _).mp
    (by cases swap <;> rfl)
  have hx : Inputs 2 (records swap) := by
    intro i a he
    have h := List.mem_iff_getElem?.mpr ⟨i, he⟩
    cases swap <;> simp [records] at h <;> omega
  have fit := Fits.of_topological (show (records swap).length ≤ 8 from Nat.le_refl 8)
    (show payloadWidth 8 2 ≤ 4 by decide) hx (fun e h => ht.ref_lt e h)
  obtain ⟨desc, hd⟩ := encodeBits_exists_iff.mpr fit
  have de : decodeBits 4 8 desc = some (records swap) := decodeBits_encodeBits hd
  have len : desc.length = 8 * Encoding.stride 4 := encodeBits_length hd
  have hc : (records swap).countP BGate.isCmp ≤ 1 := by cases swap <;> decide
  refine ⟨desc, hd, ?_⟩
  intro b y u
  obtain ⟨s, hs⟩ := (bRun_iff_legal (codeInput [b,false]) _).mpr ht
  refine ⟨(flag_iff len [b,false] 1).mpr ⟨_, de, hx, hc, s, hs⟩, ?_⟩
  obtain ⟨hr, hp, _⟩ := layout_correct (ext := [b,false]) 1 de hx hs
  have transfer (rs ps) (er : rs = IntegerValue.program (net (codeInput [b,false]) (records swap)).rows)
      (ep : ps = (net (codeInput [b,false]) (records swap)).ports.out) : expected swap b rs ps := by
    rw [er, ep]
    exact semantic swap b
  exact transfer _ _ hr hp

theorem empty (w cap : Nat) : (circuit w 0 0 cap).eval [] (flag w 0 0) = true := by
  refine (flag_iff (w := w) (n := 0) (desc := []) (by simp) [] cap).mpr ?_
  exact ⟨[], by simp [decodeBits, decodeNet], by simp [Inputs], by simp, Store.empty, rfl⟩

#print axioms changing_tapes
#print axioms empty

end CCV.RowLayout.Examples
