import CCV.SeriesDag.Laws

namespace CCV.SeriesDag.Dynamic
open Sharing Series Mantissa

def pick (m k : Nat) (x : IVec) : Int := if k < m then x k else 0

def pickB (B m : Nat) (mask zero : Bus) (a : Lines) : Build Bus :=
  seqB (parB m (chooseN B) (fun j => chooseB B (mask j) (a j) zero)) (zsumB B m)

def pickN (B m : Nat) := m * chooseN B + zsumN B m
def pickD (B m : Nat) := chooseD + zsumD B m

variable {v : Trace} {ρ : Env} {b d B m k N : Nat} {mask z : Bus} {a : Lines} {x : IVec}

theorem parCodes {f : Nat → Build Bus}
    (h : ∀ i, i < m → Spec v (b+i*N) (f i) N (fun r => Code v ρ (b+i*N+N) d B r (x i))) :
    Spec v b (parB m N f) (m*N) (fun r => Codes v ρ (b+m*N) d B m r x) := by
  apply Spec.par (fun i r => Code v ρ (b+m*N) d B r (x i))
  intro i hi
  exact (h i hi).map fun _ hr => hr.mono (end_lane hi b N) (Nat.le_refl d)

private theorem mask_spec {c : Nat} {t : Bool} {r : Bus} {u : Int}
    (hc : Bit v ρ b d c (.lit t)) (hx : Code v ρ b d B r u) (hz : Code v ρ b d B z 0) :
    Spec v b (chooseB B c r z) (chooseN B) (fun p =>
      Code v ρ (b+chooseN B) (d+chooseD) B p (if t then u else 0)) := by
  obtain ⟨n,⟨f,hf,ef⟩,en⟩ := hx
  obtain ⟨l,⟨g,hg,eg⟩,el⟩ := hz
  apply (chooseB_spec hc hf hg).map
  intro p hp
  refine ⟨_,⟨_,hp,rfl⟩,?_⟩
  rw [Words.Wire.choose_val, Words.Expr.eval, ef, eg]
  cases t <;> assumption

private theorem single_sum {f : Nat → Nat} (h : ∀ i, i < m → (f i : Int) = if k = i then x i else 0) :
    (Words.natSum m f : Int) = pick m k x := by
  induction m with
  | zero => simp [Words.natSum_zero, pick]
  | succ m ih =>
    rw [Words.natSum_succ, Int.natCast_add, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)),
      h m (Nat.lt_succ_self _), pick, pick]
    by_cases he : k = m
    · subst k; simp
    · simp only [ite_eq_right he, Int.add_zero, show k < m+1 ↔ k < m by omega]

private theorem sum_spec (h : Codes v ρ b d B m a (fun i => if k = i then x i else 0)) :
    Spec v b (zsumB B m a) (zsumN B m) (fun u =>
      Code v ρ (b+zsumN B m) (d+zsumD B m) B u (pick m k x)) := by
  let f : Nat → Words.Word := fun i => if hi : i < m then (h i hi).nat.choose else Words.Expr.var
  have hf (i : Nat) (hi : i < m) : Sharing.Rep v ρ b d B (a i) (f i) ∧
      (Words.val ρ B (f i) : Int) = if k = i then x i else 0 := by
    dsimp only [f]
    rw [dite_eq_left hi]
    obtain ⟨hr,he⟩ := (h i hi).nat.choose_spec
    refine ⟨hr,?_⟩
    rw [he]
    obtain ⟨n,_,en⟩ := h i hi
    rw [← en, Int.toNat_natCast]
    exact en
  have e := single_sum (f := fun i => Words.val ρ B (f i)) (x := x) (k := k)
    (m := m) (fun i hi => (hf i hi).2)
  have lt : Words.natSum m (fun i => Words.val ρ B (f i)) < 2^B := by
    have := Nat.two_pow_pos B
    by_cases hk : k < m
    · have h' := (hf k hk).2
      rw [ite_eq_left rfl] at h'
      rw [pick, ite_eq_left hk, ← h'] at e
      have := Words.val_lt ρ B (f k)
      omega
    · rw [pick, ite_eq_right hk] at e
      omega
  apply (sumTreeB_spec (rounds B) (rounds m) (fun i hi => (hf i hi).1)).map
  intro u hu
  refine ⟨_,⟨_,hu,?_⟩,e⟩
  rw [Words.val_sumTree ρ (Words.Bits.adds (rounds_cover B)) (rounds_cover m), Nat.mod_eq_of_lt lt]

/-- No sentinel gate: an all-false mask yields a genuine zero word. -/
theorem pick_spec (hc : ∀ j, j < m → Bit v ρ b d (mask j) (.lit (decide (k = j))))
    (hz : Code v ρ b d B z 0) (hx : Codes v ρ b d B m a x) :
    Spec v b (pickB B m mask z a) (pickN B m) (fun u =>
      Code v ρ (b+pickN B m) (d+pickD B m) B u (pick m k x)) := by
  rw [pickB, pickN, pickD, ← Nat.add_assoc b, ← Nat.add_assoc d]
  refine Spec.seq (parCodes (ρ := ρ) (B := B) (d := d+chooseD)
    (x := fun i => if k = i then x i else 0) ?_) ?_
  · intro i hi
    have hb := Nat.le_add_right b (i*chooseN B)
    simpa only [decide_eq_true_eq] using mask_spec ((hc i hi).mono hb (Nat.le_refl d))
      ((hx i hi).mono hb (Nat.le_refl d)) (hz.mono hb (Nat.le_refl d))
  · exact fun _ h => sum_spec (k := k) (x := x) h

#print axioms pick_spec

end CCV.SeriesDag.Dynamic
