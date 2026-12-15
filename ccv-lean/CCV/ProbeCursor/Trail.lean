import CCV.BuildCursor.Find
import CCV.BuildCursor.Rank
import CCV.TreeCursor.TwigBit
import CCV.Encoding.Compile

namespace CCV.ProbeCursor
open IndexExpr Registers TreeCursor Sharing BuildCursor.Post

set_option autoImplicit false

theorem sum_congr {f g : Nat → Nat} {m : Nat} (e : ∀ i, i < m → f i = g i) :
    total f m = total g m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [total, total, ih (fun i h => e i (by omega)), e m (by omega)]

theorem sum_head (f : Nat → Nat) (m : Nat) :
    total f (m+1) = f 0 + total (fun k => f (k+1)) m := by
  induction m with
  | zero => simp [total]
  | succ m ih => rw [total, ih, total, Nat.add_assoc]

theorem sum_double (f : Nat → Nat) (m : Nat) :
    total (fun i => 2 * f i) m = 2 * total f m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [total, total, ih, Nat.mul_add]

theorem sum_empty (m : Nat) : total (fun _ => 0) m = 0 := by
  induction m <;> simp_all [total]

namespace Trail

def reverse (n a : Nat) := total (fun k => a / 2^k % 2 * 2^(n-1-k)) n

private theorem high (n a : Nat) : reverse (n+1) a = 2 * reverse n a + a / 2^n % 2 := by
  unfold reverse
  rw [total, Nat.add_sub_cancel, Nat.sub_self, Nat.pow_zero, Nat.mul_one, ← sum_double]
  refine congrArg (· + a / 2^n % 2) (sum_congr fun i hi => ?_)
  rw [show n-i = n-1-i+1 by omega, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ 2]

private theorem shift (n a : Nat) : reverse n (a + 2^n) = reverse n a := by
  apply sum_congr
  intro i hi
  have hd := Nat.pow_dvd_pow 2 hi
  obtain ⟨c, hc⟩ := hd
  change 2^n = 2^(i+1) * c at hc
  rw [hc, Nat.pow_succ, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.add_mul_mod_self_left]

private theorem low {n a : Nat} (ha : a < 2^n) : reverse (n+1) a = 2 * reverse n a := by
  rw [high, Nat.div_eq_of_lt ha]; rfl

private theorem upper {n a : Nat} (ha : a < 2^n) :
    reverse (n+1) (a + 2^n) = 2 * reverse n a + 1 := by
  rw [high, shift, Nat.add_div_right _ (Nat.two_pow_pos _), Nat.div_eq_of_lt ha]

variable {v : Nat}

def reverseE (t a : Expr v) : Expr v :=
  let k : Expr (v+1) := .var 0
  .sum t.log (a.wk / Twig.place t.wk k % 2 * Twig.place t.wk (t.log.wk-1-k))

theorem eval_reverseE (t a : Expr v) (z : Nat) (s : Bank v) {n : Nat} (ht : t.eval z s = 2^n) :
    (reverseE t a).eval z s = reverse n (a.eval z s) := by
  have he : t.log.eval z s = n := by
    rw [Expr.eval, ht]
    have hn := Nat.ne_of_gt (Nat.two_pow_pos n)
    have lo := (Nat.le_log2 hn).mpr (Nat.le_refl (2^n))
    have hi := (Nat.log2_lt hn).mpr (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self n))
    omega
  rw [reverseE, Expr.eval, he, reverse]
  apply sum_congr
  intro i hi
  let k : Expr (v+1) := .var 0
  have p (e : Expr (v+1)) (h : e.eval z (push i s) ≤ n) :
      (Twig.place t.wk e).eval z (push i s) = 2 ^ e.eval z (push i s) := by
    rw [Twig.eval_place, Expr.eval_wk]
    change min (t.eval z s + 1) _ = _
    rw [ht, Nat.min_eq_right (Nat.le_succ_of_le (Nat.pow_le_pow_right (by decide) h))]
  have el : (t.log.wk-1-k).eval z (push i s) = n-1-i := by
    change t.log.wk.eval z (push i s) - 1 - i = _
    rw [Expr.eval_wk]; exact congrArg (fun l => l-1-i) he
  change a.wk.eval z (push i s) / (Twig.place t.wk k).eval z (push i s) % 2 *
    (Twig.place t.wk (t.log.wk-1-k)).eval z (push i s) = _
  rw [Expr.eval_wk, p k (Nat.le_of_lt hi), p _ (by rw [el]; omega), el]
  rfl

/-- A postorder gate is a join of a perfect tree with one additional level.
    Its aligned interval fixes the descent, low path bit first. -/
def path (cells j : Expr v) : Expr v := reverseE (cells+1) (first (cells+1) j)

theorem locate_path {cells j : Expr v} {z h : Nat} {s : Bank v}
    (hc : cells.eval z s = slots h) (hj : j.eval z s < slots h) :
    ∃ u a, Hit (2^(h+1)) (j.eval z s) u a ∧ (path cells j).eval z s = reverse (h+1) a := by
  have ht : (cells+1).eval z s = 2^(h+1) := by
    change cells.eval z s + 1 = _
    rw [hc, slots, Nat.sub_add_cancel (Nat.two_pow_pos _)]
  have hp := locate (cells+1) j z s (by rw [ht]; exact hit_exists hj)
  rw [ht] at hp
  exact ⟨_, _, hp, eval_reverseE _ _ _ _ ht⟩

end Trail

/-- Only the variable at the end of this path can affect the addressed gate.
    At an internal gate the unused suffix can be arbitrary. -/
def Along (R : Nat → Prop) (w : Nat) : Words.Expr → Prop
  | .lit _ => True
  | .var j => R j
  | .not a => Along R (w/2) a
  | .and a b | .or a b | .xor a b =>
    if w%2 = 0 then Along R (w/2) a else Along R (w/2) b

namespace Along
open Trail Encoding.Circuit

variable {R : Nat → Prop} {w cut : Nat} {e : Words.Expr}

theorem clipped (h : Along R w e) (cut : Nat) : Along R w (clip cut e) := by
  induction e generalizing w with
  | lit => trivial
  | var j => rw [clip]; split <;> first | exact h | trivial
  | not _ ih => exact ih h
  | and _ _ il ir | or _ _ il ir | xor _ _ il ir =>
    rw [Along] at h
    rw [clip, Along]
    split at h <;> simp only [*, ite_true, ite_false] <;> first | exact il h | exact ir h

theorem raw (h : ∀ i, i < cut → R i) (w : Nat) (e : Words.Expr) : Along R w (clip cut e) := by
  induction e generalizing w with
  | lit => trivial
  | var j => rw [clip]; split; exact h j ‹_›; trivial
  | not _ ih => exact ih _
  | and _ _ il ir | or _ _ il ir | xor _ _ il ir => rw [clip, Along]; split; exact il _; exact ir _

private theorem lt_of_hit {t j u a : Nat} (h : Hit t j u a) : a < t := by
  have hu : 0 < u := by rw [h.1]; exact Nat.two_pow_pos _
  have := h.2.2.1
  omega

theorem agree {f g : Bus} {h j u a : Nat} (eq : ∀ i, R i → f i = g i)
    (hit : Hit (2^(h+1)) j u a) (seen : Along R (reverse (h+1) a) e) (b : Nat) :
    slot f h e b j = slot g h e b j := by
  induction h generalizing e a j b with
  | zero =>
    cases e with
    | var i => rw [slot, slot, eq i seen]
    | _ => rfl
  | succ h ih =>
    cases e with
    | lit => rfl
    | var i => rw [slot, slot, eq i seen]
    | not _ | and _ _ | or _ _ | xor _ _ =>
      rw [slot, slot, nodeGate, nodeGate]
      rcases hit_succ_iff.mp hit with ⟨hl, hp⟩ | ⟨hl, hr, hp, ha⟩ | ⟨rfl, _, _⟩
      · change j < slots h at hl
        rw [ite_eq_left hl, ite_eq_left hl]
        rw [Along, Trail.low (lt_of_hit hp)] at seen
        exact ih hp (by simpa using seen) _
      · change slots h ≤ j at hl
        have hr' : j < slots h + slots h := by unfold slots; omega
        rw [ite_eq_right (Nat.not_lt.mpr hl), ite_eq_right (Nat.not_lt.mpr hl),
          ite_eq_left hr', ite_eq_left hr']
        have he := Trail.upper (lt_of_hit hp)
        rw [Nat.sub_add_cancel ha] at he
        rw [Along, he, show ∀ n : Nat, (2*n+1)/2 = n by intro n; omega] at seen
        exact ih hp (by simpa using seen) _
      · unfold slots
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega)]

#print axioms Trail.locate_path
#print axioms agree
end Along
end CCV.ProbeCursor
