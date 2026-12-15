import CCV.Mantissa.Engine
import CCV.Mantissa.Readout

namespace CCV.Mantissa
open Words Sharing Defect

/-- The multiplier builder receives the current weight addresses only. -/
def roundB (G : Net) (m B j : Nat) (emit : Engine) (s : Bank) : Build Bank :=
  seqB (weightsB G m B j s) fun q => seqB (emit q) (advanceB m B j s)

def roundN (m B cost j : Nat) := weightsN m B j + (cost + advanceN m B j)
def roundD (m B depth j : Nat) := weightsD B j + depth + advanceD m B j

def bankB (G : Net) (m B : Nat) (emit : Engine) : Nat → Build Bank
  | 0 => startB B
  | j+1 => seqB (bankB G m B emit j) (roundB G m B j emit)

def accumulate (initial : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => initial
  | j+1 => accumulate initial f j + f j

def bankN (m B cost : Nat) := accumulate (startN B) (roundN m B cost)
def bankD (m B depth : Nat) := accumulate 1 (roundD m B depth)

def circuitB (G : Net) (m h : Nat) (emit : Engine) : Build Bus :=
  seqB (bankB G m (bits m h) emit h) (testB m (bits m h) h)

def circuitN (m h cost : Nat) := bankN m (bits m h) cost h + testN m (bits m h) h
def circuitD (m h depth : Nat) := bankD m (bits m h) depth h + testD (bits m h) h

variable {G : Net} {v : Trace} {ρ : Env} {base b d m B j h cost depth : Nat}
  {emit : Engine} {s : Bank} {Y : Values}

theorem round_spec (hg : Ordered G m) (hh : Half G m) (hB : 1 ≤ B) (hu : tau B ≤ 1/32)
    (hp : Computes v ρ base G m B emit cost depth) (hb : base ≤ b)
    (hs : State v ρ b d B j m s Y) :
    Spec v b (roundB G m B j emit s) (roundN m B cost j)
      (fun a => State v ρ (b+roundN m B cost j) (d+roundD m B depth j) B (j+1) m a
        (advance G B (taylor G m B) Y)) := by
  dsimp only [roundB, roundN, roundD]
  rw [← Nat.add_assoc b, ← Nat.add_assoc (b+weightsN m B j), ← Nat.add_assoc d,
    ← Nat.add_assoc d]
  refine Spec.seq (weights_spec hg hh hs) ?_
  intro q hq
  refine Spec.seq (hp _ (Nat.le_trans hb (Nat.le_add_right _ _)) _ q _ hq) ?_
  intro u hu'
  apply advance_spec hg hB hu _ hu'
  intro i hi
  exact (hs i hi).mono (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))

theorem bank_spec (hg : Ordered G m) (hh : Half G m)
    (hp : Computes v ρ base G m (bits m h) emit cost depth) (j : Nat) :
    let B := bits m h
    Spec v base (bankB G m B emit j) (bankN m B cost j)
      (fun a => State v ρ (base+bankN m B cost j) (bankD m B depth j) B j m a (stage G m h j)) := by
  induction j with
  | zero => exact start_spec (bits_pos m h)
  | succ j ih =>
    let B := bits m h
    change Spec v base (seqB (bankB G m B emit j) (roundB G m B j emit))
      (bankN m B cost j + roundN m B cost j)
      (fun a => State v ρ (base+(bankN m B cost j + roundN m B cost j))
        (bankD m B depth j + roundD m B depth j) B (j+1) m a
        (advance G B (taylor G m B) (stage G m h j)))
    rw [← Nat.add_assoc base]
    exact Spec.seq ih fun _ hs => round_spec hg hh (bits_pos m h) (tau_bits_le m h) hp
      (Nat.le_add_right _ _) hs

theorem circuit_spec (hg : Ordered G m) (hh : Half G m)
    (hp : Computes v ρ base G m (bits m h) emit cost depth) :
    Spec v base (circuitB G m h emit) (circuitN m h cost)
      (fun r => Answers v (base+circuitN m h cost) (circuitD m h depth) m r (approx G m h)) := by
  unfold circuitB circuitN circuitD
  rw [← Nat.add_assoc base]
  exact Spec.seq (bank_spec hg hh hp h) fun _ hs => test_spec (bits_pos m h) hs

/-- The input prefix may supply source signs to the integer circuit. Its
    wiring, size and depth proof are separate from this composition theorem. -/
def SeriesBlock (xs : List Bool) (base : Nat) (G : Net) (m B : Nat) (emit : Engine)
    (cost depth : Nat) : Prop :=
  ∀ v, Sharing.Rep v (inputEnv xs) base 0 base id Expr.var →
    Computes v (inputEnv xs) base G m B emit cost depth

variable {xs : List Bool}

theorem compile_bank (hg : Ordered G m) (hh : Half G m)
    (hp : SeriesBlock xs base G m (bits m h) emit cost depth) (j : Nat) :
    let B := bits m h
    let p := bankB G m B emit j
    Built (inputsDag base) p (bankN m B cost j) ∧
      ∀ i, i < m → RegAt (fromInputs base p) xs (bankD m B depth j) B j ((p base).out i)
        (stage G m h j i) := by
  let p := bankB G m (bits m h) emit j
  have e := bank_spec hg hh (hp _ (inputs_rep base p xs)) j
  obtain ⟨hn,hs,hgates,hr⟩ := compile_spec (d := inputsDag base) (x := xs) (p := p) e
  exact ⟨⟨hn,hs,hgates⟩, fun i hi => (hr i hi).read (Nat.le_of_eq hn.symm)⟩

private theorem compile_answers {p : Build Bus} {n : Nat}
    (e : Spec (dagTrace (fromInputs base p) xs) base p n
      (fun r => Answers (dagTrace (fromInputs base p) xs) (base+n) d m r Y)) :
    Built (inputsDag base) p n ∧ DivBus (fromInputs base p) m d (p base).out ∧
      ∀ i, i < m → (fromInputs base p).eval xs ((p base).out i) = decide (1 < Y i) := by
  obtain ⟨hn,hs,hgates,hr⟩ := compile_spec (d := inputsDag base) (x := xs) (p := p) e
  have he : base+n ≤ (fromInputs base p).size := Nat.le_of_eq hn.symm
  exact ⟨⟨hn,hs,hgates⟩,fun i hi => ⟨Nat.lt_of_lt_of_le (hr i hi).1 he,
    (hr i hi).2.1⟩,fun i hi => (hr i hi).2.2⟩

theorem compile_circuit (hg : Ordered G m) (hh : Half G m)
    (hp : SeriesBlock xs base G m (bits m h) emit cost depth) :
    let p := circuitB G m h emit
    let C := fromInputs base p
    let r := (p base).out
    Built (inputsDag base) p (circuitN m h cost) ∧ DivBus C m (circuitD m h depth) r ∧
      ∀ i, i < m → C.eval xs (r i) = decide (1 < approx G m h i) := by
  let p := circuitB G m h emit
  exact compile_answers (xs := xs) (base := base) (p := p)
    (circuit_spec hg hh (hp _ (inputs_rep base p xs)))

#print axioms round_spec
#print axioms bank_spec
#print axioms circuit_spec
#print axioms compile_bank
#print axioms compile_circuit

end CCV.Mantissa
