import CCV.BooleanInput
import CCV.Series.Main
import CCV.Mantissa.Weights
import CCV.Mantissa.Step
import CCV.Mantissa.Readout

namespace CCV.IntegerValue

open Model Lift Lift.Scalar Mantissa

abbrev Cells := Nat → Nat × Nat

def aligned (c : Nat × Nat) := c.1 * 2^c.2

def rates (g : Nat → Series.Row) (B : Nat) (y : Cells) : Series.IVec := fun i =>
  match g i with
  | .avg a b => (thetaQ B (aligned (y a)) (aligned (y b)) : Int)
  | _ => 0

/-- Integer-only stages. A cell holds the significand and the biased exponent. -/
def stages (g : Nat → Series.Row) (m B : Nat) : Nat → Cells
  | 0 => fun _ => (2^(B-1), 0)
  | j+1 =>
    let y := stages g m B j
    let z := Series.ievaluate B m g (rates g B y)
    fun i => updateVal B (y i).1 (z i).toNat (2^Series.outputScale B m) (y i).2

def answers (g : Nat → Series.Row) (m h : Nat) (i : Nat) : Bool :=
  let B := Defect.bits m h
  decide (2^(B-1+h) < aligned (stages g m B h i))

def program (rs : List (Row lang)) (i : Nat) : Series.Row :=
  match rs[i]? with
  | some (.src true) => .plus
  | some (.un _ a) => .inv a
  | some (.bin _ a b) => .avg a b
  | _ => .minus

def ports (n cap : Nat) (x : Nat → Bool) (gs : List BGate) (p : Nat) : Option Bool :=
  let a := net x gs
  (a.ports.out p).map (answers (program a.rows) (11*n) (BooleanValue.rounds cap))

def evaluate (w n cap : Nat) (desc ext : List Bool) : Option (Nat → Option Bool) :=
  if (Encoding.acceptBits w n ext.length cap desc.length).eval (Encoding.codeInput desc) then
    (Encoding.decodeBits w n desc).map (ports n cap (Encoding.codeInput ext))
  else none

variable {G : Defect.Net} {m B j i h : Nat} {y : Cells} {z : Defect.Values}

structure Padded (G : Defect.Net) (m : Nat) : Prop where
  ordered : Defect.Ordered G m
  half : Half G m
  outside : ∀ i, m ≤ i → G i = .src false

def Represents (m B j : Nat) (y : Cells) (z : Defect.Values) : Prop :=
  ∀ i, i < m → Mantissa.Rep B j (y i).2 (y i).1 (z i)

theorem rates_eq (hg : Padded G m) (hy : Represents m B j y z) :
    rates (Series.layout G) B y = Series.weightCodes B (Defect.weights G B z) := by
  funext l
  unfold rates Series.layout Series.importRows Defect.shapes Series.weightCodes Defect.weights
  by_cases hl : l < m
  · have hv := hg.ordered l hl
    cases e : G l with
    | src t => cases t <;> exact (Series.encode_zero B).symm
    | recip => exact (Series.encode_zero B).symm
    | avg a b p =>
      rw [e, Defect.Gate.Valid] at hv
      rw [hg.half l hl a b p e]
      have ha := hy a (Nat.lt_trans hv.1 hl)
      have hb := hy b (Nat.lt_trans hv.2.1 hl)
      exact encode_eq (thetaQ_quant B ha.align_pos hb.align_pos (Rat.pow_pos (by decide))
        ha.align.symm hb.align.symm)
  · rw [hg.outside l (Nat.le_of_not_lt hl)]
    exact (Series.encode_zero B).symm

theorem represents (hg : Padded G m) (h j : Nat) :
    Represents m (Defect.bits m h) j (stages (Series.layout G) m (Defect.bits m h) j)
      (Defect.stage G m h j) := by
  let B := Defect.bits m h
  have hB : 1 ≤ B := Defect.bits_pos m h
  induction j with
  | zero =>
    intro l _
    refine ⟨Nat.le_refl 0, Nat.le_refl _, Nat.pow_lt_pow_right (by decide) (by omega : B-1 < B), ?_⟩
    change (1 : Rat) = ((2^(B-1) : Nat) : Rat) * (Defect.sigPow 0 / (2 : Rat)^(B-1))
    rw [Rat.natCast_pow, Rat.natCast_ofNat, show Defect.sigPow 0 = 1 by decide +kernel,
      Rat.mul_comm, Rat.div_mul_cancel (Rat.ne_of_gt (Rat.pow_pos (by decide)))]
  | succ j ih =>
    intro l hl
    have hf := (numerator_spec hg.ordered (Defect.stage_pos hg.ordered h j)
      (Defect.tau_bits_le m h) hl).2.2.2
    simp only [stages, rates_eq hg ih]
    exact (ih l hl).step hB hf

/-- Width, exact rescaling and bounded intermediates for the *computed* weights. -/
theorem integer_bounds (hg : Padded G m) (h j : Nat) :
    let B := Defect.bits m h
    let g := Series.layout G
    let y := stages g m B j
    let w := rates g B y
    Series.Correct B m g (Defect.weights G B (Defect.stage G m h j)) w ∧
      Series.width B m ≤ 2048 * Defect.D m h ^ 3 ∧ 40 * Series.rounds m ≤ B ∧
      ∀ i, i < m → (y i).1 < 2^B ∧ (y i).2 < 2^expWidth j ∧
        aligned (y i) < 2^alignWidth B j ∧ 0 < Series.ievaluate B m g w i ∧
        (Series.ievaluate B m g w i).toNat < 2^factorWidth B m := by
  have rep := represents hg h j
  dsimp only
  rw [rates_eq hg rep]
  obtain ⟨hc,hw,hr⟩ := Series.verified_stage hg.ordered h j
  refine ⟨hc,hw,hr,fun l hl => ?_⟩
  have hf := numerator_spec hg.ordered (Defect.stage_pos hg.ordered h j) (Defect.tau_bits_le m h) hl
  exact ⟨(rep l hl).fit.2,(rep l hl).fit.1,(rep l hl).align_lt,hf.1,hf.2.1⟩

theorem answers_eq (hg : Padded G m) (h : Nat) (hi : i < m) :
    answers (Series.layout G) m h i = decide (1 < Defect.approx G m h i) :=
  threshold_eq (represents hg h h i hi).align

variable {rs : List (Row lang)} {n cap : Nat} {x : Nat → Bool} {gs : List BGate} {s : Store Bool}

theorem program_eq (rs : List (Row lang)) : program rs = Series.layout (BooleanValue.circuit rs) := by
  funext l
  unfold program Series.layout Series.importRows Defect.shapes BooleanValue.circuit
  cases rs[l]? with
  | none => rfl
  | some row => cases row with
    | src t => cases t <;> rfl
    | un | bin => rfl

theorem padded (ht : Topo rs) (hm : rs.length ≤ m) : Padded (BooleanValue.circuit rs) m := by
  have pad (l : Nat) (hl : rs.length ≤ l) : BooleanValue.circuit rs l = .src false := by
    simp [BooleanValue.circuit, List.getElem?_eq_none hl]
  refine ⟨?_, ?_, fun l hl => pad l (Nat.le_trans hm hl)⟩
  · intro l _
    by_cases hl : l < rs.length
    · exact BooleanValue.ordered ht l hl
    · rw [pad l (Nat.le_of_not_lt hl)]; trivial
  · intro l _ a b p e
    unfold BooleanValue.circuit at e
    cases he : rs[l]? with
    | none => simp [he] at e
    | some r => cases r <;> simp [he, BooleanValue.translated] at e; exact e.2.2.symm

private theorem exact_pad (G : Defect.Net) (h : Nat) (hi : i < n) (hn : n ≤ m) :
    Defect.exactAt G h m i = Defect.exactAt G h n i := by
  induction hn with
  | refl => rfl
  | @step k hk ih =>
    have ne : i ≠ k := Nat.ne_of_lt (Nat.lt_of_lt_of_le hi hk)
    simpa only [Defect.exactAt, ite_eq_right ne] using ih

theorem ports_correct (hr : bRun x gs = some s) (hn : gs.length ≤ n)
    (hc : gs.countP BGate.isCmp ≤ cap) : ports n cap x gs = s.out := by
  let a := net x gs
  have hm : a.rows.length ≤ 11*n := Nat.le_trans (row_bound x gs) (Nat.mul_le_mul_left 11 hn)
  have ht := (wiring hr).1
  have hg := padded ht hm
  funext p
  unfold ports
  cases hp : s.out p with
  | none =>
    obtain ⟨_,cert,_⟩ := history (PosRat.scale (BooleanValue.rounds cap)) hr
    have he : (net x gs).ports.out p = none := (cert.vacant hp).1
    simp only [he, Option.map_none]
  | some bit =>
    obtain ⟨v,X,addr,hv,hX,gap⟩ := Capacity.boolean_separation (Capacity.blocks_pos cap)
      (Nat.le_of_lt (Capacity.blocks_spec cap).1) hr hc hp
    have hv' := Nat.lt_of_lt_of_le hv hm
    simp only [addr, Option.map_some, Option.some.injEq, program_eq, answers_eq hg _ hv']
    apply Defect.scalar_readout hg.ordered (BooleanValue.rounds cap) hv'
    rw [exact_pad _ _ hv hm, BooleanValue.exact_eq ht (BooleanValue.rounds cap) hv X hX,
      Rat.div_def, Rat.one_mul]
    exact gap

theorem evaluate_eq (w n cap : Nat) (desc ext : List Bool) :
    evaluate w n cap desc ext = BooleanInput.evaluate w n cap desc ext := by
  unfold evaluate BooleanInput.evaluate
  split
  next ok =>
    obtain ⟨gs,hd,_,hc,s,hs⟩ := (Encoding.eval_acceptBits w n ext.length cap desc
      (Encoding.codeInput ext)).mp ok
    have hn := Nat.le_of_eq (Encoding.decodeBits_eq_some_iff.mp hd).1
    rw [hd, Option.map_some, Option.map_some, ports_correct hs hn hc, BooleanValue.ports_correct hs hc]
  · rfl

theorem evaluate_iff (w n cap : Nat) (desc ext : List Bool) (out : Nat → Option Bool) :
    evaluate w n cap desc ext = some out ↔
      ∃ gs, Encoding.decodeBits w n desc = some gs ∧ Encoding.Inputs ext.length gs ∧
        gs.countP BGate.isCmp ≤ cap ∧ ∃ s, bRun (Encoding.codeInput ext) gs = some s ∧ s.out = out := by
  rw [evaluate_eq, BooleanInput.evaluate_iff]

namespace OrderedPairs

open Encoding.Extra.Named

def value (m w n cap : Nat) (bs : List Bool) : Option Bool :=
  (Encoding.Extra.Tape.fromList m (size m w n) (2+w+n+n) bs).bind fun b =>
    (decode cap b).bind fun d => ports (w+n) cap b.input d.gates (d.loc d.time.val d.wire)

theorem value_iff (m w n cap : Nat) (bs : List Bool) (bit : Bool) :
    value m w n cap bs = some bit ↔
      ∃ (b : Data m w n) (d : Task m w n), bs = List.ofFn b.bits ∧ Reads b d ∧
        Model.Named.count d.steps ≤ cap ∧ d.state b.input d.time.val d.wire = bit := by
  rw [← BooleanInput.OrderedPairs.value_iff]
  unfold value BooleanInput.OrderedPairs.value
  cases Encoding.Extra.Tape.fromList m (size m w n) (2+w+n+n) bs with
  | none => rfl
  | some b =>
    simp only [Option.bind_some]
    cases hd : decode cap b with
    | none => rfl
    | some d =>
      obtain ⟨s, hs, _⟩ := Model.Named.simulate b.input d.source d.steps
      have hc : d.gates.countP BGate.isCmp ≤ cap := by
        rw [Task.gates, Model.Named.compile_count]; exact (decode_iff.mp hd).2
      have hn : d.gates.length ≤ w+n := by
        rw [Task.gates, Model.Named.compile_length]
        exact Nat.add_le_add_left (by simpa using Model.Named.count_le_length d.steps) w
      simp only [Option.bind_some, ports_correct (gs := d.gates) hs hn hc,
        BooleanValue.ports_correct (gs := d.gates) hs hc]

end OrderedPairs

#print axioms rates_eq
#print axioms represents
#print axioms integer_bounds
#print axioms answers_eq
#print axioms padded
#print axioms ports_correct
#print axioms evaluate_eq
#print axioms evaluate_iff
#print axioms OrderedPairs.value_iff

end CCV.IntegerValue
