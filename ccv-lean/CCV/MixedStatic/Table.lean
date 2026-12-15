import CCV.MixedStatic.Base
import CCV.MixedCoefficients.Ports

namespace CCV.MixedStatic
open MixedSeries MixedClear MixedCoefficients Sharing Words

variable {v : Trace} {ρ : Env} {z d B n N : Nat}

def Field.read {α : Type} (F : Field) (R : System α) (i : Nat) : α :=
  match F with
  | .u => R.u i
  | .A r => R.A i r
  | .Q r s => R.Q i r s

/-- The entire zero tensor can share these two gates, independently of width. -/
def zeroPortB : Build Port :=
  seqB (treeLitB false) fun lo =>
  seqB (treeLitB true) fun hi =>
  pureB ⟨fun _ => lo, fun l => if l = 0 then hi else lo⟩

theorem zeroPort_spec : Spec v z zeroPortB 2 (fun p => Entry v ρ (z+2) d B p fzero) := by
  refine Spec.seq (m := 1) (treeLitB_spec (ρ := ρ) false) ?_
  intro lo hlo
  refine Spec.seq (m := 0) (treeLitB_spec (ρ := ρ) true) ?_
  intro hi hhi
  have hl := hlo.mono (Nat.le_succ (z+1)) (Nat.zero_le d)
  have hh := hhi.mono (Nat.le_refl _) (Nat.zero_le d)
  have hu : U v ρ (z+2) d (B+2) (fun _ => lo) 0 := by
    refine ⟨Wire.unitAt (B+2), ?_, by simp [Wire.unit_val]⟩
    intro l h
    simpa only [Wire.unitAt, decide_eq_false (Nat.ne_of_lt h)] using hl
  refine Spec.pure ⟨Ports.signed hu (Nat.zero_le _), ⟨Wire.unitAt 0, ?_, ?_⟩, Nat.zero_lt_one⟩
  · intro l _
    by_cases e : l = 0
    · simpa [Wire.unitAt, e] using hh
    · simpa [Wire.unitAt, e] using hl
  · simp [Wire.unit_val, fzero]

def constantSystem {α : Type} (x : α) : System α :=
  ⟨fun _ => x, fun _ _ => x, fun _ _ _ => x⟩

def emptyTableB : Build (System Port) := seqB zeroPortB fun p => pureB (constantSystem p)

theorem emptyTable_spec : Spec v z emptyTableB 2 (fun r =>
    Inputs v ρ (z+2) d n B r (constantSystem fzero)) := by
  refine Spec.seq (m := 0) (zeroPort_spec (ρ := ρ) (d := d) (B := B)) ?_
  intro p hp
  exact Spec.pure ⟨fun _ _ => hp, fun _ _ _ _ => hp, fun _ _ _ _ _ _ => hp⟩

def column : Nat → Field
  | 0 => .u
  | r+1 => .A r

/-- One independent lane for u and each linear column of each flat row. -/
def tableB (n N : Nat) (emit : Nat → Field → Build Port) : Build (System Port) :=
  seqB zeroPortB fun p =>
  seqB (parB n ((n+1)*N) fun i => parB (n+1) N fun r => emit i (column r)) fun rows =>
  pureB ⟨fun i => rows i 0, fun i r => rows i (r+1), fun _ _ _ => p⟩

def tableN (n N : Nat) := 2 + n*((n+1)*N)

theorem table_size (n N z : Nat) (emit : Nat → Field → Build Port) :
    (tableB n N emit z).size = tableN n N := rfl

theorem table_spec {R : System Fraction} {emit : Nat → Field → Build Port}
    (hq : ∀ i r s, R.Q i r s = fzero)
    (he : ∀ i, i < n → ∀ F : Field, ∀ a, z ≤ a →
      Spec v a (emit i F) N (fun p => Entry v ρ (a+N) d B p (F.read R i))) :
    Spec v z (tableB n N emit) (tableN n N) (fun r =>
      Inputs v ρ (z+tableN n N) d n B r R) := by
  let E := z+tableN n N
  let C := fun i r p => Entry v ρ E d B p ((column r).read R i)
  unfold tableB tableN
  refine Spec.seq (zeroPort_spec (ρ := ρ) (d := d) (B := B)) ?_
  intro p hp
  refine Spec.seq (m := 0) (Spec.par (fun i (ps : Nat → Port) =>
    ∀ r, r < n+1 → C i r (ps r)) ?_) ?_
  · intro i hi
    apply Spec.par (C i)
    intro r hr
    have endRow := Mantissa.end_lane hi (z+2) ((n+1)*N)
    have endCell := Mantissa.end_lane hr (z+2+i*((n+1)*N)) N
    apply (he i hi (column r) _ (by omega)).map
    exact fun _ h => h.mono (by unfold E tableN; omega) (Nat.le_refl _)
  intro ps hs
  refine Spec.pure ⟨fun i hi => hs i hi 0 (Nat.succ_pos _),
    fun i hi r hr => hs i hi (r+1) (Nat.succ_lt_succ hr), ?_⟩
  intro i _ r _ s _
  rw [hq]
  exact hp.mono (by omega) (Nat.le_refl _)

theorem tableN_poly {a b : Nat → Nat} (ha : Poly a) (hb : Poly b) :
    Poly (fun l => tableN (a l) (b l)) :=
  (Poly.const 2).add (ha.mul ((ha.add (Poly.const 1)).mul hb))

#print axioms zeroPort_spec
#print axioms emptyTable_spec
#print axioms table_size
#print axioms table_spec
#print axioms tableN_poly

end CCV.MixedStatic
