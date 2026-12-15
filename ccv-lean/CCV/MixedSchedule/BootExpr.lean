import CCV.MixedSchedule.BootSelect
import CCV.MixedSchedule.BootBits

namespace CCV.MixedSchedule.Boot

open Words MixedInput Encoding.Extra.Mixed

variable {m P a k : Nat} (hn : 3 ≤ a+1) {u : Data m P (a+1)}

/-- Only the numerical specification uses the concatenated list. -/
def sample (u : Data m P (a+1)) (i : Fin (pad P)) (c : Fin (a+1)) : Rat :=
  raw (boot hn u)[i.val]?.join c

theorem sample_width (ha : ok u = true) (i : Fin (pad P)) (c : Fin (a+1)) :
    (sample hn u i c).num.natAbs < 2^width P (a+1) ∧ (sample hn u i c).den < 2^width P (a+1) := by
  by_cases hi : i.val < (boot hn u).length
  · obtain ⟨r, j, he, hj⟩ := cover hn ha hi
    rw [sample, locate hn ha he hj]
    exact chunk_width hn P (records u r) j.val c
  have hz : sample hn u i c = 0 := by
    rw [sample, List.getElem?_eq_none (Nat.le_of_not_gt hi)]
    cases c using Fin.cases <;> rfl
  rw [hz]
  have hw : 0 < width P (a+1) := by unfold width; omega
  exact ⟨Nat.two_pow_pos _, Nat.pow_lt_pow_right (by decide : 1 < 2) hw⟩

def numerator (m : Nat) (i : Fin (pad P)) (c : Fin (a+1)) : Bits.Signed :=
  ⟨field hn m i fun v => decide ((raw v c).num < 0),
   fun j => field hn m i fun v => Encoding.Extra.digit (raw v c).num.natAbs j⟩

def denominator (m : Nat) (i : Fin (pad P)) (c : Fin (a+1)) : Word :=
  fun j => field hn m i fun v => Encoding.Extra.digit (raw v c).den j

theorem numerator_eval (ha : ok u = true) (i : Fin (pad P)) (c : Fin (a+1)) :
    (numerator hn m i c).value u.env (width P (a+1)) = (sample hn u i c).num := by
  have e : val u.env (width P (a+1)) (numerator hn m i c).mag = (sample hn u i c).num.natAbs := by
    refine Eq.trans (Encoding.Extra.val_congr (σ := u.env) ?_)
      (Encoding.Extra.val_binary _ (sample_width hn ha i c).1)
    intro j _
    exact field_eval hn ha i (fun v => Encoding.Extra.digit (raw v c).num.natAbs j)
  have s : ((numerator hn m i c).sign).eval u.env = decide ((sample hn u i c).num < 0) :=
    field_eval hn ha i (fun v => decide ((raw v c).num < 0))
  simp only [Bits.Signed.value, e, s, decide_eq_true_eq]
  split <;> omega

theorem denominator_eval (ha : ok u = true) (i : Fin (pad P)) (c : Fin (a+1)) :
    val u.env (width P (a+1)) (denominator hn m i c) = (sample hn u i c).den := by
  refine Eq.trans (Encoding.Extra.val_congr (σ := u.env) ?_)
    (Encoding.Extra.val_binary _ (sample_width hn ha i c).2)
  intro j _
  exact field_eval hn ha i (fun v => Encoding.Extra.digit (raw v c).den j)

/-- A fixed formula on the original input bits, with a single rounding per coordinate. -/
def expr (m : Nat) (i : Fin (pad P)) (c : Fin (a+1)) : Word :=
  quantize (width P (a+1)) (bits P (a+1)) (numerator hn m i c) (denominator hn m i c)

theorem expr_val (ha : ok u = true) (i : Fin (pad P)) (c : Fin (a+1)) :
    sval u.env (2*width P (a+1)+1) (expr hn m i c) =
      Spin.Grid.code (grid P (a+1)) (sample hn u i c) :=
  quantize_val u.env _ _ _ (show bits P (a+1) < width P (a+1) by unfold width; omega)
    (numerator_eval hn ha i c) (denominator_eval hn ha i c)

theorem expr_eq (ha : ok u = true) (i : Fin (pad P)) (c : Fin (a+1)) (hk : k < width P (a+1)) :
    (expr hn m i c k).eval u.env = (bank hn u i c).getLsbD k := by
  rw [low_bit u.env _ hk (show width P (a+1) ≤ 2*width P (a+1)+1 by omega), expr_val hn ha,
    bank, word_bit _ hk, bit_eq hn u ha]
  rfl

theorem expr_depth (m : Nat) (i : Fin (pad P)) (c : Fin (a+1)) :
    Shallow (2*width P (a+1)+1) (expr hn m i c)
      (fieldDepth m P (a+1) + quantDepth (width P (a+1))) := by
  apply quantize_depth
  · exact ⟨field_depth hn m i _, fun _ _ => field_depth hn m i _⟩
  · exact fun _ _ => field_depth hn m i _

#print axioms sample_width
#print axioms numerator_eval
#print axioms denominator_eval
#print axioms expr_val
#print axioms expr_eq
#print axioms expr_depth

end CCV.MixedSchedule.Boot
