import CCV.SeriesDag.Laws
import CCV.SeriesDag.AluWord
import CCV.SeriesDag.AluShift

namespace CCV.SeriesDag
open Sharing Series

variable {v : Trace} {ρ : Env} {b d W B : Nat} {a : Bus} {x : Int}

theorem zlit_spec (hw : 0 < W) (hx : Signed W x) :
    Spec v b (zlitB W x) W (fun r => Z v ρ (b+W) d W r x) := by
  let bit := fun i => (x % radix W).toNat.testBit i
  have h : Spec v b (zlitB W x) (W*1)
      (fun r => Rep v ρ (b+W) d W r (fun i => .lit (bit i))) := by
    unfold zlitB Rep
    apply Spec.par (fun i j => Bit v ρ (b+W) d j (.lit (bit i)))
    intro i hi
    exact (treeLitB_spec (ρ := ρ) (bit i)).map fun _ hj =>
      hj.mono (by omega) (Nat.zero_le d)
  rw [Nat.mul_one] at h
  exact h.map fun _ hr => ⟨_,hr,sval_literal ρ (alu_fits hw hx)⟩

theorem zextend_spec (hw : B < W) (hx : Mantissa.Code v ρ b d B a x) :
    Spec v b (lowB W B a) (lowN W) (fun r => Z v ρ (b+lowN W) (d+lowD) W r x) := by
  obtain ⟨_,⟨f,hf,rfl⟩,rfl⟩ := hx
  apply (lowB_spec W hf).map
  intro _ hr
  refine ⟨_,hr,?_⟩
  cases W with
  | zero => omega
  | succ n =>
    have hn : B ≤ n := Nat.le_of_lt_succ hw
    rw [Words.sval, Words.Wire.low_val, Nat.min_eq_left hn]
    simp [Words.Wire.low, Nat.not_lt.mpr hn, Words.Expr.eval]

theorem zshr_spec (k : Nat) (hw : 0 < W) (hx : Z v ρ b d W a x) :
    Z v ρ b d W (zshr W k a) (x / radix k) := by
  obtain ⟨f,hf,rfl⟩ := hx
  refine ⟨_,?_,sval_ashr ρ f W k⟩
  intro i _
  change Bit v ρ b d (zshr W k a i) (Words.signPad W f (k+i))
  rw [zshr, Words.signPad, ite_eq_right (Nat.ne_of_gt hw), Nat.add_comm k i]
  exact hf _ (by omega)

theorem alu : Alu where
  lit := zlit_spec
  extend := zextend_spec
  add := by
    rintro v ρ b d W a c x y hw ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩ hz
    exact (addB_spec (rounds W) hf hg).map fun _ hr =>
      ⟨_,hr,Words.sval_add ρ (rounds_cover W) f g (alu_fits hw hz)⟩
  sub := by
    rintro v ρ b d W a c x y hw ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩ hz
    exact (subB_spec (rounds W) hf hg).map fun _ hr =>
      ⟨_,hr,Words.sval_sub ρ (rounds_cover W) f g (alu_fits hw hz)⟩
  shl := by
    rintro v ρ b d W a x k hw ⟨f,hf,rfl⟩ hz
    exact (pushB_spec k hf).map fun _ hr => ⟨_,hr,sval_shl ρ f k (alu_fits hw hz)⟩
  shr := zshr_spec
  choose := by
    rintro v ρ b d W a c x y s t hs ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
    exact (chooseB_spec hs hf hg).map fun _ hr =>
      ⟨_,hr,Words.Bits.sval_choose ρ W (.lit t) f g⟩

#print axioms zlit_spec
#print axioms zextend_spec
#print axioms zshr_spec
#print axioms alu

end CCV.SeriesDag
