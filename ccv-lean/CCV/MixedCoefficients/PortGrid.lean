import CCV.MixedCoefficients.PortTree
import CCV.MixedCoefficients.PortSource

namespace CCV.MixedCoefficients.Ports
open CCV.Sharing CCV.MixedClear CCV.MixedSeries CCV.SeriesDag
open CCV.Series (rounds isum)

structure Matrix (n : Nat) where
  a : Port
  z : Fin n → Port

structure MatrixAt {n : Nat} (v : Trace) (ρ : Env) (s d B : Nat) (m : Matrix n)
    (x : FMat n) : Prop where
  a : Entry v ρ s d B m.a x.a
  z : ∀ i, Entry v ρ s d B (m.z i) (x.z i)

variable {v : Trace} {ρ : Env} {s d B W b k p : Nat} {zero : Port} {den : Bus}
  {a : Nat → Bus} {u : WordsIn k}

def coord (zero : Port) (a : Matrix (k+1)) : Nat → Port
  | 0 => a.a
  | c+1 => if h : c < k then a.z (Fin.castSucc (⟨c,h⟩ : Fin k)) else zero

theorem MatrixAt.coord {m : Matrix (k+1)} {x : FMat (k+1)} (ha : MatrixAt v ρ s d B m x)
    (hz : Entry v ρ s d B zero fzero) (c : Nat) :
    Entry v ρ s d B (Ports.coord zero m c) (mcoord x c) := by
  cases c with
  | zero => exact ha.a
  | succ c =>
    simp only [Ports.coord, mcoord]
    split
    · exact ha.z _
    · exact hz

/-- Input column 0 is scalar. All `k+1` stored words are sign-extended by
    aliases; only the missing coordinate needs gates. The denominator is
    shared across the entire grid, e.g. from `Mantissa.unit_number`. -/
def loadB (B W k : Nat) (zero : Port) (den : Bus) (a : Nat → Bus) : Build (Matrix (k+1)) :=
  let col := fun i => signWire W 0 (a i)
  seqB (zsumB (B+2) k (fun i => col (i+1))) fun sum =>
  seqB (negB B zero ⟨sum,den⟩) fun last =>
  pureB ⟨⟨col 0,den⟩, fun i => if i.val < k then ⟨col (i.val+1),den⟩ else last⟩

def loadN (B k : Nat) := zsumN (B+2) k + negN B
def loadD (B k : Nat) := zsumD (B+2) k + negD B

@[simp] theorem load_size (B W k : Nat) (zero : Port) (den : Bus) (a : Nat → Bus) (s : Nat) :
    (loadB B W k zero den a s).size = loadN B k := by
  simp only [loadB, seqB, zsumB, sumTreeB_size, negB, subB_size, pureB, Nat.add_zero]
  rfl

theorem load_spec (hw : 0 < W) (hw' : W ≤ B+2) (hc : loadBits k p b ≤ B)
    (hu : ∀ i, (u.2 i).natAbs ≤ 2^b)
    (hz : Entry v ρ s d B zero fzero) (hd : U v ρ s d (B+2) den (2^p))
    (ha : Z v ρ s d W (a 0) u.1) (hf : ∀ i : Fin k, Z v ρ s d W (a (i.val+1)) (u.2 i)) :
    Spec v s (loadB B W k zero den a) (loadN B k) (fun m =>
      MatrixAt v ρ (s+loadN B k) (d+loadD B k) B m (load p u)) := by
  have hv : MixedDag.SmallVec k b (freeAt u.2) := by
    intro i hi; rw [freeAt, dite_eq_left hi]; exact hu _
  have hs : MixedBridge.ShortEntry B (dyadic p (isum k (freeAt u.2))) := by
    unfold loadBits at hc
    exact ⟨Nat.le_trans (MixedDag.SmallVec.isum_bound hv) (Nat.pow_le_pow_right (by decide) (by omega)),
      Nat.pow_le_pow_right (by decide) (by omega : p ≤ B)⟩
  have hv' (i : Nat) (hi : i < k) :
      Z v ρ s d (B+2) (signWire W 0 (a (i+1))) (freeAt u.2 i) := by
    rw [freeAt, dite_eq_left hi]
    exact MixedDag.widen_spec (hf ⟨i,hi⟩) hw hw'
  dsimp only [loadB, loadN, loadD]
  rw [← Nat.add_assoc s, ← Nat.add_assoc d]
  refine Spec.seq (zsum_spec (Nat.succ_pos _) hv' (MixedDag.port_signed hs.1)) ?_
  intro sum hsum
  have he := Nat.le_add_right s (zsumN (B+2) k)
  have ht := Nat.le_add_right d (zsumD (B+2) k)
  have hq : Entry v ρ (s+zsumN (B+2) k) (d+zsumD (B+2) k) B ⟨sum,den⟩
      (dyadic p (isum k (freeAt u.2))) :=
    ⟨hsum, hd.mono he ht, Nat.two_pow_pos _⟩
  refine Spec.seq (m := 0) (neg_spec (hz.mono he ht) hq hs) ?_
  intro last hlast
  have he' := Nat.le_trans he (Nat.le_add_right _ (negN B))
  have ht' := Nat.le_trans ht (Nat.le_add_right _ (negD B))
  refine Spec.pure ⟨⟨(MixedDag.widen_spec ha hw hw').mono he' ht', hd.mono he' ht',
    Nat.two_pow_pos p⟩, fun i => ?_⟩
  by_cases hi : i.val < k
  · simp only [load, ite_eq_left hi, dite_eq_left hi]
    exact ⟨(MixedDag.widen_spec (hf ⟨i.val,hi⟩) hw hw').mono he' ht',
      hd.mono he' ht', Nat.two_pow_pos p⟩
  · simp only [load, ite_eq_right hi, dite_eq_right hi]
    exact hlast

def basisB (B k c : Nat) (zero one : Port) :=
  loadB B (B+2) k zero one.den fun i => if c = i then one.num else zero.num

theorem basis_spec {one : Port} (hk : k ≤ B) (hz : Entry v ρ s d B zero fzero)
    (ho : Entry v ρ s d B one fone) (c : Nat) :
    Spec v s (basisB B k c zero one) (loadN B k) (fun m =>
      MatrixAt v ρ (s+loadN B k) (d+loadD B k) B m (mbasis k c)) := by
  unfold basisB mbasis
  refine load_spec (b := 0) (Nat.succ_pos _) (Nat.le_refl _) hk ?_ hz ho.den ?_ ?_
  · intro i; dsimp only; split <;> decide
  · dsimp only; split
    · exact ho.num
    · exact hz.num
  · intro i; dsimp only; split
    · exact ho.num
    · exact hz.num

theorem loadN_poly {B k : Nat → Nat} (hb : Poly B) (hk : Poly k) :
    Poly (fun i => loadN (B i) (k i)) := by
  have hw := hb.add (Poly.const 2)
  exact (zsumN_poly hw hk).add (hw.minus (rounds_short hw))

#print axioms MatrixAt.coord
#print axioms load_spec
#print axioms basis_spec
#print axioms loadN_poly

end CCV.MixedCoefficients.Ports
