import CCV.SeriesDag.Laws
import CCV.SeriesDag.AluWord

namespace CCV.SeriesDag
open Sharing Series

variable {v : Trace} {ρ : Env} {b d W U n : Nat} {z : Int}
  {a c : Nat → Bus} {x y : IVec}

/-- The low bits of any longer signed word are its residue, including negative inputs. -/
private theorem low_residue (ρ : Env) (f : Words.Word) (hu : W ≤ U) :
    (Words.val ρ W f : Int) = Words.sval ρ U f % radix W := by
  rw [Words.Wire.narrow ρ f hu, Int.natCast_emod]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hu
  rcases Words.val_eq_sval ρ (W+k) f with h | h
  · rw [h]; rfl
  · rw [h, Nat.pow_add, Int.natCast_mul, Int.add_mul_emod_self_left]; rfl

theorem Z.narrow {r : Bus} (h : Z v ρ b d U r z) (hw : 0 < W) (hu : W ≤ U)
    (hz : Signed W z) : Z v ρ b d W r z := by
  obtain ⟨f,hf,rfl⟩ := h
  refine ⟨f,hf.take hu,?_⟩
  have hm := (low_residue ρ f (Nat.le_refl W)).symm.trans (low_residue ρ f hu)
  have hb : (Words.sval ρ W f + Words.signedBias W) % radix W =
      (Words.sval ρ U f + Words.signedBias W) % radix W := by
    rw [Int.add_emod, Int.add_emod (Words.sval ρ U f), hm]
  have hl := Words.sval_fits ρ W f
  have hr := alu_fits hw hz
  unfold radix at hb
  rw [Int.emod_eq_of_lt hl.1 hl.2, Int.emod_eq_of_lt hr.1 hr.2] at hb
  omega

private theorem witnesses (h : ∀ i, i < n → Z v ρ b d W (a i) (x i)) :
    ∃ f : Nat → Words.Word, (∀ i, i < n → Rep v ρ b d W (a i) (f i)) ∧
      ∀ i, i < n → Words.sval ρ W (f i) = x i := by
  let f : Nat → Words.Word := fun i => if hi : i < n then (h i hi).choose else Words.Expr.var
  have e (i : Nat) (hi : i < n) : Rep v ρ b d W (a i) (f i) ∧ Words.sval ρ W (f i) = x i := by
    dsimp only [f]
    rw [dite_eq_left hi]
    exact (h i hi).choose_spec
  exact ⟨f,fun i hi => (e i hi).1,fun i hi => (e i hi).2⟩

private theorem intSum_eq (h : ∀ i, i < n → x i = y i) : Words.intSum n x = isum n y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Words.intSum, isum, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self _)]

theorem zsum_spec (hw : 0 < W) (h : ∀ i, i < n → Z v ρ b d W (a i) (x i))
    (hz : Signed W (isum n x)) : Spec v b (zsumB W n a) (zsumN W n)
      (fun r => Z v ρ (b+zsumN W n) (d+zsumD W n) W r (isum n x)) := by
  obtain ⟨f,hf,he⟩ := witnesses h
  apply (sumTreeB_spec (rounds W) (rounds n) hf).map
  intro r hr
  refine ⟨_,hr,?_⟩
  have e := intSum_eq (x := fun i => Words.sval ρ W (f i)) he
  rw [Words.sval_sumTree_exact ρ (Words.Bits.adds (rounds_cover W)) (rounds_cover n), e]
  rw [e]
  exact alu_fits hw hz

theorem zdot_spec (hw : 0 < W) (hx : ∀ i, i < n → Z v ρ b d W (a i) (x i))
    (hy : ∀ i, i < n → Z v ρ b d W (c i) (y i)) (hz : Signed W (isum n (fun i => x i * y i))) :
    Spec v b (zdotB W n a c) (zdotN W n)
      (fun r => Z v ρ (b+zdotN W n) (d+zdotD W n) W r (isum n (fun i => x i * y i))) := by
  obtain ⟨f,hf,ex⟩ := witnesses hx
  obtain ⟨g,hg,ey⟩ := witnesses hy
  apply (sDotWordB_spec (dotH W n) (rounds n) hf hg).map
  intro r hr
  refine Z.narrow (U := 2*W + rounds n) ⟨_,hr,?_⟩ hw (by omega) hz
  rw [dotH, Words.sval_sDotWord ρ (rounds_cover (2*W + rounds n)) (rounds_cover n)]
  apply intSum_eq
  intro i hi
  rw [ex i hi, ey i hi]

theorem trees : Trees := ⟨zsum_spec, zdot_spec⟩

#print axioms Z.narrow
#print axioms zsum_spec
#print axioms zdot_spec
#print axioms trees

end CCV.SeriesDag
