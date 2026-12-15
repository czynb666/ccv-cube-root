import CCV.MixedDigits.Bank

namespace CCV.MixedDigits.Term
open Sharing MixedClear MixedCoefficients MixedCoefficients.Ports MixedSeries MixedBridge

variable {v : Trace} {ρ : Env} {s d B n j h : Nat} {a : Bank} {x : Term n}

def child : Term n → Nat → Term n
  | .neg u, _ | .inv u, _ => u
  | .add u w, i | .mul u w, i => if i = 0 then u else w
  | .sum f, i => if hi : i < n then f ⟨i, hi⟩ else .zero
  | _, _ => .zero

theorem Valid.child_valid (hx : Valid j (h+1) x) (i : Nat) : Valid j h (x.child i) := by
  cases hx <;> simp only [child] <;> first | exact .zero | assumption | split <;> first
    | assumption | exact .zero | apply_assumption

private def leaf (a : Bank) : Term n → Port
  | .one => a.one
  | .dim => a.dim
  | .scale => a.scale
  | _ => a.zero

theorem leaf_spec (ha : Ready v ρ s d B n j a) (hx : Valid j 0 x) :
    Entry v ρ s d B (leaf a x) (x.eval j) := by
  cases hx
  · exact ha.zero
  · exact ha.one
  · exact ha.dim
  · exact ha.scale

def opN (B n : Nat) := negN B + plusN B + mulN B + sumN B n
def opD (B n : Nat) := negD B + plusD B + mulD B + sumD B n

private def op (B : Nat) (a : Bank) (p : Nat → Port) : Term n → Build Port
  | .neg _ => negB B a.zero (p 0)
  | .inv _ => pureB (swap (p 0))
  | .add _ _ => plusB B (p 0) (p 1)
  | .mul _ _ => mulB B (p 0) (p 1)
  | .sum _ => sumB B n a.zero p
  | y => pureB (leaf a y)

private def pad (N : Nat) (p : Build Port) : Build Port := fun z =>
  let m := p z
  ⟨N, fun i => if i < m.size then m.gate i else .lit false, m.out⟩

private theorem pad_spec {N D M E : Nat} {p : Build Port} {q : Fraction}
    (hp : Spec v s p M (fun r => Entry v ρ (s+M) (d+E) B r q)) (hm : M ≤ N) (he : E ≤ D) :
    Spec v s (pad N p) N (fun r => Entry v ρ (s+N) (d+D) B r q) := by
  intro e
  have hr : Reads v s (p s) M := by
    intro i hi hi'
    have eq := e i (Nat.lt_of_lt_of_le hi' hm) (Nat.lt_of_lt_of_le hi' hm)
    simpa only [pad, ite_eq_left hi] using eq
  obtain ⟨hs, hv, ho⟩ := hp hr
  refine ⟨rfl, ?_, ho.mono (Nat.add_le_add_left hm s) (Nat.add_le_add_left he d)⟩
  intro i _
  simp only [pad]
  split
  · exact hv i ‹_›
  · exact True.intro

private theorem alias_spec {N D : Nat} {p : Port} {q : Fraction} (hp : Entry v ρ s d B p q) :
    Spec v s (pad N (pureB p)) N (fun r => Entry v ρ (s+N) (d+D) B r q) :=
  pad_spec (M := 0) (E := 0) (Spec.pure hp) (Nat.zero_le _) (Nat.zero_le _)

def layerB (B : Nat) (a : Bank) (x : Term n) (p : Nat → Port) := pad (opN B n) (op B a p x)

private theorem neg_le (B n : Nat) : negN B ≤ opN B n ∧ negD B ≤ opD B n := by
  unfold opN opD; omega
private theorem plus_le (B n : Nat) : plusN B ≤ opN B n ∧ plusD B ≤ opD B n := by
  unfold opN opD; omega
private theorem mul_le (B n : Nat) : mulN B ≤ opN B n ∧ mulD B ≤ opD B n := by
  unfold opN opD; omega
private theorem sum_le (B n : Nat) : sumN B n ≤ opN B n ∧ sumD B n ≤ opD B n :=
  ⟨Nat.le_add_left .., Nat.le_add_left ..⟩

theorem layer_spec {p : Nat → Port} (hn : 3 ≤ n) (hw : limit n j (h+1) ≤ B)
    (ha : Ready v ρ s d B n j a) (hx : Valid j (h+1) x)
    (hp : ∀ i, i < n → Entry v ρ s d B (p i) ((x.child i).eval j)) :
    Spec v s (layerB B a x p) (opN B n)
      (fun r => Entry v ρ (s+opN B n) (d+opD B n) B r (x.eval j)) := by
  have ht := Nat.le_trans (limit_step n j h) hw
  have hs := hx.small hw
  have h₀ := hp 0 (by omega)
  have h₁ := hp 1 (by omega)
  cases hx with
  | zero => exact alias_spec ha.zero
  | one => exact alias_spec ha.one
  | dim => exact alias_spec ha.dim
  | scale => exact alias_spec ha.scale
  | neg hu => exact pad_spec (neg_spec ha.zero h₀ (hu.small ht)) (neg_le B n).1 (neg_le B n).2
  | inv hu hpos => exact alias_spec (swap_spec h₀ (hu.small ht) hpos)
  | add hu hy =>
    exact pad_spec (plus_spec h₀ h₁ (hu.small ht) (hy.small ht) hs) (plus_le B n).1 (plus_le B n).2
  | mul hu hy =>
    exact pad_spec (mul_spec h₀ h₁ (hu.small ht) (hy.small ht) hs) (mul_le B n).1 (mul_le B n).2
  | @sum _ f hf =>
    have ha' (i : Fin n) : Entry v ρ s d B (p i.val) ((f i).eval j) := by
      simpa only [child, dite_eq_left i.isLt] using hp i.val i.isLt
    have hm : (limit n j h + 1)*n ≤ B := Nat.le_trans (Nat.le_add_left ..) hw
    exact pad_spec (fsum_spec hm (fun i => (hf i).small (Nat.le_refl _)) ha.zero ha')
      (sum_le B n).1 (sum_le B n).2

def cost (B n : Nat) : Nat → Nat
  | 0 => 0
  | h+1 => n * cost B n h + opN B n

/-- Each level has one equal-sized lane per coordinate. Empty children are zero. -/
def emit (B : Nat) (a : Bank) : Nat → Term n → Build Port
  | 0, x => pureB (leaf a x)
  | h+1, x => seqB (parB n (cost B n h) fun i => emit B a h (x.child i)) (layerB B a x)

@[simp] theorem emit_size (B : Nat) (a : Bank) (h : Nat) (x : Term n) (s : Nat) :
    (emit B a h x s).size = cost B n h := by cases h <;> rfl

theorem emit_spec (hn : 3 ≤ n) (hw : limit n j h ≤ B)
    (ha : Ready v ρ s d B n j a) (hx : Valid j h x) :
    Spec v s (emit B a h x) (cost B n h) (fun p =>
      Entry v ρ (s+cost B n h) (d+h*opD B n) B p (x.eval j)) := by
  induction h generalizing s x with
  | zero =>
    simp only [emit, cost, Nat.zero_mul, Nat.add_zero]
    exact Spec.pure (leaf_spec ha hx)
  | succ h ih =>
    have ht := Nat.le_trans (limit_step n j h) hw
    rw [emit, cost, Nat.succ_mul, ← Nat.add_assoc s, ← Nat.add_assoc d]
    refine Spec.seq (Spec.par (fun i r => Entry v ρ (s+n*cost B n h) (d+h*opD B n) B r
      ((x.child i).eval j)) ?_) ?_
    · intro i hi
      apply (ih ht (ha.mono (Nat.le_add_right s (i*cost B n h)) (Nat.le_refl _)) (hx.child_valid i)).map
      exact fun _ he => he.mono (Mantissa.end_lane hi _ _) (Nat.le_refl _)
    intro p hp
    exact layer_spec hn hw (ha.mono (Nat.le_add_right ..) (Nat.le_add_right ..)) hx hp

#print axioms layer_spec
#print axioms emit_size
#print axioms emit_spec
end CCV.MixedDigits.Term
