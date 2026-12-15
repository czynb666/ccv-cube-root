import CCV.MixedInvRoute.Base
import CCV.MixedBridge.Bank
import CCV.MixedKernel.Grid
import CCV.MixedSchedule.BoundsShape
import CCV.SeriesDag.Alu
import CCV.Sharing.TreeWide

namespace CCV.MixedInvRoute
open MixedSchedule Sharing SeriesDag

/-- The two literals are shared by all coordinates. Position W lies outside
    the word, so only the scalar lane has a set bit in the fallback. -/
def safeB (P k a flag : Nat) (src : Bus) : Build (Nat → Bus) :=
  let W := width P (k+1)
  seqB (treeLitB false) fun z =>
  seqB (treeLitB true) fun o =>
  parB (k+1) (chooseN W) fun c =>
    chooseB W flag (MixedBridge.wordsIn W src (MixedBridge.lane k a c))
      (treeUnit z o (if c = 0 then MixedSchedule.bits P (k+1) else W))

def safeN (P k : Nat) := 2 + (k+1) * chooseN (width P (k+1))
def safeD : Nat := chooseD

@[simp] theorem safe_size (P k a flag : Nat) (src : Bus) (s : Nat) :
    (safeB P k a flag src s).size = safeN P k := by
  rw [safeN, Nat.add_assoc 1 1]
  rfl

theorem safeN_eq (P k : Nat) : safeN P k = 2 + (k+1) * (width P (k+1) * 15) := rfl

def safeOut (P k s : Nat) : Nat → Bus := fun c j =>
  root (s+2+c*chooseN (width P (k+1))+j*slots 3) 3

theorem safe_out (P k a flag : Nat) (src : Bus) (s : Nat) :
    (safeB P k a flag src s).out = safeOut P k s := rfl

theorem safeOut_bounds (P k s : Nat) {c j : Nat} (hc : c < k+1) (hj : j < width P (k+1)) :
    s+2 ≤ safeOut P k s c j ∧ safeOut P k s c j < s+safeN P k := by
  have he := Mantissa.end_lane hc (s+2) (chooseN (width P (k+1)))
  simp only [safeOut, root, safeN, chooseN, show slots 3 = 15 from rfl] at he ⊢
  omega

variable {v : Trace} {ρ : Env} {s d P k a flag : Nat} {src : Bus} {bit : Bool}
  {f : Tape P (k+1)}

private theorem unit_lane {z o p W : Nat} (c : Nat) (hp : p+1 < W)
    (hz : Bit v ρ s d z (.lit false)) (ho : Bit v ρ s d o (.lit true)) :
    Z v ρ s d W (treeUnit z o (if c = 0 then p else W))
      (if c = 0 then ((2^p : Nat) : Int) else 0) := by
  refine ⟨_, treeUnit_rep W _ hz ho, ?_⟩
  cases W with
  | zero => omega
  | succ w =>
    have h := Nat.lt_of_succ_lt_succ hp
    rw [Words.sval, Words.Wire.unit_val]
    by_cases hc : c = 0 <;> simp [hc, h, Nat.ne_of_gt h, Words.Wire.unitAt, Words.Expr.eval]

theorem safe_spec (ha : a < pad P) (hf : Route.TapeWires v ρ s d f src)
    (hbit : Bit v ρ s d flag (.lit bit)) :
    Spec v s (safeB P k a flag src) (safeN P k) (fun out =>
      MixedKernel.WordsAt v ρ (s+safeN P k) (d+safeD) (width P (k+1)) out
        (if bit then MixedBridge.rowWords f a else unitWords k (MixedSchedule.bits P (k+1)))) := by
  let W := width P (k+1)
  let p := MixedSchedule.bits P (k+1)
  let values := fun c => if bit then MixedBridge.words f (MixedBridge.lane k a c)
    else if c = 0 then ((2^p : Nat) : Int) else 0
  have hp : p+1 < W := by unfold W p width; omega
  dsimp only [safeB]
  rw [safeN, ← Nat.add_assoc s, Nat.add_assoc 1 1]
  refine Spec.seq (treeLitB_spec (ρ := ρ) false) ?_
  intro z hz
  refine Spec.seq (treeLitB_spec (ρ := ρ) true) ?_
  intro o ho
  refine Spec.map (P := fun out => ∀ c, c < k+1 →
    Z v ρ (s+2+(k+1)*chooseN W) (d+safeD) W (out c) (values c)) ?_ ?_
  · apply parZ
    intro c hc
    have hs := Nat.le_add_right (s+2) (c*chooseN W)
    have hb := Nat.le_trans (Nat.le_add_right s 2) hs
    have hw := MixedBridge.rep_words hf _ (MixedBridge.lane_lt ha hc)
    exact alu.choose (hbit.mono hb (Nat.le_refl d)) (hw.mono hb (Nat.le_refl d))
      (unit_lane c hp (hz.mono (Nat.le_trans (Nat.le_succ _) hs) (Nat.zero_le d))
        (ho.mono hs (Nat.zero_le d)))
  · intro out h
    cases bit <;> exact ⟨h 0 (Nat.succ_pos k), fun i => h _ (Nat.succ_lt_succ i.isLt)⟩

theorem safeN_poly {P k : Nat → Nat} (hp : Poly P) (hk : Poly k) :
    Poly (fun i => safeN (P i) (k i)) := by
  have hn := hk.add (Poly.const 1)
  have hw : Poly (fun i => width (P i) (k i+1)) := by
    obtain ⟨e, he⟩ := (hp.add hn).add (Poly.const 2)
    refine ⟨e*17, fun i => ?_⟩
    rw [Nat.pow_mul]
    exact Nat.le_trans (Nat.le_add_right _ 2) (Nat.le_trans
      (Bounds.parameters (P i) (k i+1)).word.poly (Nat.pow_le_pow_left (he i) 17))
  exact (Poly.const 2).add (hn.mul hw.selects)

theorem safeD_bound : safeD ≤ 4 := Nat.le_refl _

#print axioms safe_size
#print axioms safeN_eq
#print axioms safe_out
#print axioms safeOut_bounds
#print axioms safe_spec
#print axioms safeN_poly
#print axioms safeD_bound

end CCV.MixedInvRoute
