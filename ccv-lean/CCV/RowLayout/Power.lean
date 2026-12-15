import CCV.RowLayout.Base

namespace CCV.RowLayout
open Words Sharing

/-- Row-major view of the preceding layer. Outside the matrix, wrap both
    coordinates so that even the total variable map uses only old wires. -/
private def squareSrc (N : Nat) (a : Grid) : Bus := fun i => a (i / N % N) (i % N)

private def squareExpr (N p q : Nat) : Expr :=
  Encoding.anyTree N fun r => .and (.var (r + N*p)) (.var (q + N*r))

private def squareB (N h : Nat) (a : Grid) : Build Grid :=
  parB N (N * slots (h+1)) fun p =>
    patches N (h+1) (squareExpr N p) (squareSrc N a)

/-- Every layer reads the roots of its predecessor, never its expanded formulas. -/
def powerB (N h k : Nat) (a : Grid) : Build Grid :=
  match k with
  | 0 => pureB a
  | k+1 => seqB (powerB N h k a) (squareB N h)

def powerN (N h k : Nat) := k * (N * (N * slots (h+1)))
def powerD (h k : Nat) := k * (h+2)

theorem power_size (N h k : Nat) (a : Grid) (b : Nat) :
    (powerB N h k a b).size = powerN N h k := by
  induction k with
  | zero => simp only [powerB, pureB, powerN, Nat.zero_mul]
  | succ k ih =>
    change (powerB N h k a b).size + N * (N * slots (h+1)) = _
    rw [ih, powerN, powerN, Nat.succ_mul]

theorem powerN_height_le (w n m N k : Nat) :
    powerN N (Encoding.height w n m) k ≤ k * (N * (N * (8 * Encoding.scale w n m))) := by
  refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_))
  have hp : Encoding.scale w n m ≠ 0 := by unfold Encoding.scale; omega
  have := Nat.log2_self_le hp
  rw [slots, Encoding.height, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]
  omega

variable {v : Trace} {ρ : Env} {b d N h p q : Nat} {a : Grid} {f : Nat → Nat}

private theorem square_models (ha : Links v ρ b d N a f) (hN : 0 < N) (e : Expr) :
    Models v (v.val ∘ squareSrc N a) b d (squareSrc N a) e e := by
  induction e with
  | lit => exact .lit _
  | var i =>
    have t := ha _ (Nat.mod_lt (i / N) hN) _ (Nat.mod_lt i hN)
    exact .var ⟨t.lt, rfl, t.depth⟩
  | and _ _ l r => exact .and l r
  | or _ _ l r => exact .or l r
  | xor _ _ l r => exact .xor l r
  | not _ l => exact .not l

private theorem square_eval (hf : Closed N f) (ha : Links v ρ b d N a f)
    (hp : p < N) (hq : q < N) :
    (squareExpr N p q).eval (v.val ∘ squareSrc N a) = decide (f (f p) = q) := by
  have read {i j : Nat} (hi : i < N) (hj : j < N) :
      (v.val ∘ squareSrc N a) (j + N*i) = true ↔ f i = j := by
    rw [Function.comp_apply, squareSrc, Nat.add_mul_div_left _ _ (by omega : 0 < N),
      Nat.div_eq_of_lt hj, Nat.zero_add, Nat.mod_eq_of_lt hi, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hj, (ha i hi j hj).eval, Expr.eval, decide_eq_true_eq]
  apply Bool.eq_iff_iff.mpr
  simp only [squareExpr, Encoding.eval_anyTree, Expr.eval, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨r, hr, l, u⟩
    rw [(read hp hr).mp l]
    exact (read hr hq).mp u
  · intro e
    exact ⟨f p, hf p hp, (read hp (hf p hp)).mpr rfl, (read (hf p hp) hq).mpr e⟩

private theorem square_spec (hn : N ≤ 2^h) (hf : Closed N f) (ha : Links v ρ b d N a f) :
    Spec v b (squareB N h a) (N * (N * slots (h+1))) (fun u =>
      Links v ρ (b + N * (N * slots (h+1))) (d + (h+2)) N u (fun p => f (f p))) := by
  unfold squareB Links
  apply Spec.par (fun i (r : Bus) => ∀ j, j < N → Bit v ρ (b + N * (N * slots (h+1)))
    (d + (h+2)) (r j) (.lit (decide (f (f i) = j))))
  intro i hi
  have hs : Shallow N (squareExpr N i) (h+1) := by
    intro j _
    rw [Nat.add_comm h 1]
    exact Encoding.depth_anyTree_of_le (d := 1) hn (fun _ _ => Nat.le_refl _)
  have hb := Nat.le_add_right b (i * (N * slots (h+1)))
  have hN : 0 < N := by omega
  apply (patches_spec (fun j _ => (square_models ha hN (squareExpr N i j)).mono hb
    (Nat.le_refl d)) hs).map
  intro r hr j hj
  have bound := Nat.mul_le_mul_right (N * slots (h+1)) hi
  rw [Nat.succ_mul] at bound
  have t := hr j hj
  exact ⟨Nat.lt_of_lt_of_le t.lt (by omega), t.eval.trans (square_eval hf ha hi hj),
    Nat.le_trans t.depth (by omega)⟩

private theorem power_closed (hf : Closed N f) (k : Nat) : Closed N (jump k f) := by
  induction k with
  | zero => exact hf
  | succ k ih => exact fun i hi => ih _ (ih i hi)

theorem power_spec (hn : N ≤ 2^h) (hf : Closed N f) (ha : Links v ρ b d N a f) (k : Nat) :
    Spec v b (powerB N h k a) (powerN N h k) (fun u =>
      Links v ρ (b + powerN N h k) (d + powerD h k) N u (jump k f)) := by
  induction k with
  | zero =>
    simp only [powerB, powerN, powerD, Nat.zero_mul, Nat.add_zero, jump]
    exact Spec.pure ha
  | succ k ih =>
    have sn : powerN N h (k+1) = powerN N h k + N * (N * slots (h+1)) := Nat.succ_mul _ _
    have sd : powerD h (k+1) = powerD h k + (h+2) := Nat.succ_mul _ _
    rw [powerB, sn, sd, ← Nat.add_assoc b, ← Nat.add_assoc d, jump]
    exact Spec.seq ih fun _ ht => square_spec hn (power_closed hf k) ht

#print axioms power_size
#print axioms powerN_height_le
#print axioms power_spec

end CCV.RowLayout
