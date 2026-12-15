import CCV.Mantissa.ReprBasic
import CCV.Sharing.Div

namespace CCV.Mantissa
open Words Sharing Replay

/-- The word is a proof witness; only addresses travel through the builder. -/
def Number (v : Trace) (ρ : Env) (b d w : Nat) (a : Bus) (n : Nat) : Prop :=
  ∃ x, Sharing.Rep v ρ b d w a x ∧ val ρ w x = n

def Code (v : Trace) (ρ : Env) (b d w : Nat) (a : Bus) (z : Int) : Prop :=
  ∃ n : Nat, Number v ρ b d w a n ∧ (n : Int) = z

/-- Mantissa first, then biased exponent. -/
abbrev Reg := Bus × Bus
abbrev Bank := Nat → Reg
abbrev Lines := Nat → Bus

def Register (v : Trace) (ρ : Env) (b d B j : Nat) (a : Reg) (x : Rat) : Prop :=
  ∃ k n, Number v ρ b d B a.1 n ∧ Number v ρ b d (expWidth j) a.2 k ∧ Rep B j k n x

def State (v : Trace) (ρ : Env) (b d B j m : Nat) (a : Bank) (y : Defect.Values) : Prop :=
  ∀ i, i < m → Register v ρ b d B j (a i) (y i)

def Codes (v : Trace) (ρ : Env) (b d w m : Nat) (a : Lines) (z : Nat → Int) : Prop :=
  ∀ i, i < m → Code v ρ b d w (a i) (z i)

variable {v : Trace} {ρ : Env} {b b' d d' w n k B j m : Nat} {a : Bus} {z : Int}
  {r : Reg} {x : Rat} {D : Dag} {xs : List Bool}

theorem Number.mono (h : Number v ρ b d w a n) (hb : b ≤ b') (hd : d ≤ d') :
    Number v ρ b' d' w a n := by
  obtain ⟨u, hu, e⟩ := h
  exact ⟨u, hu.mono hb hd, e⟩

theorem Number.fit (h : Number v ρ b d w a n) : n < 2^w := by
  obtain ⟨u, _, rfl⟩ := h
  exact val_lt ρ w u

theorem Code.mono (h : Code v ρ b d w a z) (hb : b ≤ b') (hd : d ≤ d') :
    Code v ρ b' d' w a z := by
  obtain ⟨u, hu, e⟩ := h
  exact ⟨u, hu.mono hb hd, e⟩

theorem Code.nat (h : Code v ρ b d w a z) : Number v ρ b d w a z.toNat := by
  obtain ⟨u, hu, rfl⟩ := h
  exact hu

theorem Register.mono (h : Register v ρ b d B j r x) (hb : b ≤ b') (hd : d ≤ d') :
    Register v ρ b' d' B j r x := by
  obtain ⟨k,n,hn,hk,hr⟩ := h
  exact ⟨k,n,hn.mono hb hd,hk.mono hb hd,hr⟩

theorem Register.stored (h : Register v ρ b d B j r x) : Defect.Stored B j x := by
  obtain ⟨_,_,_,_,hr⟩ := h
  exact hr.stored

theorem State.positive {s : Bank} {y : Defect.Values} (h : State v ρ b d B j m s y) :
    Defect.Positive y m := by
  intro i hi
  obtain ⟨_,_,_,_,hr⟩ := h i hi
  exact hr.pos

theorem Number.read (h : Number (dagTrace D xs) ρ b d w a n) (hb : b ≤ D.size) :
    DivBus D w d a ∧ busValue D xs w a = n := by
  obtain ⟨_,hr,he⟩ := h
  exact ⟨fun i hi => ⟨Nat.lt_of_lt_of_le (hr i hi).lt hb, (hr i hi).depth⟩,
    hr.busValue_eq.trans he⟩

theorem Register.read (h : Register (dagTrace D xs) ρ b d B j r x) (hb : b ≤ D.size) :
    DivBus D B d r.1 ∧ DivBus D (expWidth j) d r.2 ∧
      Rep B j (busValue D xs (expWidth j) r.2) (busValue D xs B r.1) x := by
  obtain ⟨k,n,hn,hk,hr⟩ := h
  obtain ⟨an,en⟩ := hn.read hb
  obtain ⟨ak,ek⟩ := hk.read hb
  rw [en,ek]
  exact ⟨an,ak,hr⟩

theorem end_lane {i : Nat} (hi : i < m) (b n : Nat) : b+i*n+n ≤ b+m*n := by
  rw [Nat.add_assoc, ← Nat.succ_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _

theorem unit_number (h : k < w) : Spec v b (unitB w k) (unitN w)
    (fun a => Number v ρ (b+unitN w) (d+unitD) w a (2^k)) := by
  apply (unitB_spec (v := v) (ρ := ρ) (d := d) w k).map
  exact fun _ ha => ⟨_,ha, (Wire.unit_val ρ k w).trans (ite_eq_left h)⟩

theorem zero_number (w : Nat) : Spec v b (zeroB w) (zeroN w)
    (fun a => Number v ρ (b+zeroN w) (d+zeroD) w a 0) := by
  have he : val ρ w (fun _ => .lit false) = 0 := by
    induction w with
    | zero => rfl
    | succ w ih => simp [val, Expr.eval, ih]
  exact (zeroB_spec (d := d) (ρ := ρ) w).map fun _ ha => ⟨_,ha,he⟩

/-- All initial rows share the very same two buses. -/
def startB (B : Nat) : Build Bank :=
  seqB (unitB B (B-1)) fun n =>
  seqB (zeroB (expWidth 0)) fun e => pureB (fun _ => (n,e))

def startN (B : Nat) := unitN B + (zeroN (expWidth 0) + 0)

theorem start_spec (hB : 1 ≤ B) : Spec v b (startB B) (startN B)
    (fun s => State v ρ (b+startN B) 1 B 0 m s Defect.ones) := by
  refine Spec.seq (unit_number (ρ := ρ) (d := 0) (show B-1 < B by omega)) ?_
  intro n hn
  refine Spec.seq (zero_number (ρ := ρ) (d := 0) (expWidth 0)) ?_
  intro e he
  apply Spec.pure
  intro i _
  refine ⟨0,2^(B-1), hn.mono (by unfold startN; omega) (Nat.le_refl _),
    he.mono (by unfold startN; omega) (Nat.le_refl _), by decide, Nat.le_refl _,
    Nat.pow_lt_pow_right (by decide) (by omega), ?_⟩
  change (1 : Rat) = _ * (Defect.sigPow 0 / _)
  rw [Rat.natCast_pow, Rat.natCast_ofNat, show Defect.sigPow 0 = 1 by decide +kernel,
    Rat.mul_comm, Rat.div_mul_cancel (Rat.ne_of_gt (Rat.pow_pos (by decide)))]

#print axioms Register.read
#print axioms start_spec

end CCV.Mantissa
