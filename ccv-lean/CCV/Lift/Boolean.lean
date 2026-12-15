import CCV.Lift.BooleanNet
import CCV.Lift.BooleanBound
import CCV.Lift.Scalar

namespace CCV.Lift.Scalar

open CCV.Model Positive

variable {F : Type} [Positive F] {x : Nat → Bool} {gs : List BGate} {s : Store Bool}

/-- Simultaneous certificates for every external port and the actual
address-free pair process with precisely the comparison schedule. -/
theorem history (R : F) (h : bRun x gs = some s) :
    ∃ d, Certified (boolean x) (emit x) (alg R) (Cert R) Step gs s d ∧
      Evolution (SlotStep F) (gs.map BGate.isCmp) (History.active d) (History.saved d) := by
  obtain ⟨d, hd⟩ := certify (bRun_iff_trace.mp h) (template x) (local_rule x R)
  exact ⟨d, hd, slots hd.history⟩

theorem all_ports (R : F) (h : bRun x gs = some s) :
    ∃ d, History BGate.refs Step gs d ∧ d.used = s.used ∧
      ∀ p b, s.out p = some b → ∃ i X t,
        (net x gs).ports.out p = some i ∧ i < (net x gs).rows.length ∧
        read (alg R) (net x gs).rows i = some X ∧ d.out p = some t ∧
        (if b then R * inv t ≤ X else X ≤ t * inv R) := by
  obtain ⟨d, hd, _⟩ := history R h
  refine ⟨d, hd.history, hd.history.used.trans hd.compiled.trace.used.symm, ?_⟩
  intro p b hp
  obtain ⟨i, X, t, hi, hb, hv, ht, _, pr⟩ := hd.all_ports p b hp
  refine ⟨i, X, t, hi, hb, hv, ht, ?_⟩
  cases b
  · exact (cert_false_iff ..).mp pr
  · exact (cert_true_iff ..).mp pr

namespace PosRat

def four : PosRat := ⟨4, by decide⟩

theorem scale_add (n m : Nat) : scale (n + m) = scale n * scale m := by
  apply ext
  change (9 / 8 : Rat) ^ (n + m) = (9 / 8 : Rat) ^ n * (9 / 8 : Rat) ^ m
  induction m with
  | zero => rw [Nat.add_zero, Rat.pow_zero, Rat.mul_one]
  | succ m ih => rw [Nat.add_succ, Rat.pow_succ, ih, Rat.pow_succ, Rat.mul_assoc]

theorem coarse_scale (n : Nat) : coarse n ≤ scale (16 * n) := by
  induction n with
  | zero => change (1 : Rat) ≤ (9 / 8 : Rat) ^ 0; rw [Rat.pow_zero]; exact Rat.le_refl
  | succ n ih =>
    have small : (half : PosRat) ≤ scale (16 * n) :=
      le_trans half_le_one (le_trans (coarse_mono (Nat.zero_le n)) ih)
    have three : (one + one + one : PosRat) ≤ scale 16 := by
      change (1 + 1 + 1 : Rat) ≤ (9 / 8 : Rat) ^ 16
      decide +kernel
    rw [Nat.mul_succ, scale_add]
    apply le_trans _ (mul_mono _ three)
    rw [mul_add, mul_add, mul_one]
    exact add_mono (add_mono ih ih) small

theorem margin {n : Nat} {d : PosRat} (hd : d ≤ coarse n) :
    (four * d).val < (scale (16 * (n + 1))).val := by
  have lt : four.val < (scale 16).val := by decide +kernel
  apply Rat.not_le.mp
  intro bad
  have le : scale (16 * (n + 1)) ≤ four * d := bad
  have k := le_trans le (mul_mono four (le_trans hd (coarse_scale n)))
  rw [Nat.mul_succ, scale_add, mul_comm four] at k
  have h := mul_mono (inv (scale (16 * n))) k
  rw [inv_mul_cancel, inv_mul_cancel] at h
  exact Rat.not_le.mpr lt h

theorem fallback_peak (n : Nat) :
    Peak (SlotStep PosRat) n (fun d => (four * d).val < (scale (16 * (n + 1))).val) := by
  intro fees now past hist hfee d hd
  exact margin (coarse_peak n fees now past hist hfee d hd)

theorem gap {R X d : PosRat} {b : Bool} (pr : Cert R b X d) (room : (four * d).val < R.val) :
    if b then 4 < X.val else X.val < (4 : Rat)⁻¹ := by
  have bad : ¬ R ≤ four * d := Rat.not_le.mpr room
  cases b with
  | true =>
    apply Rat.not_le.mp
    intro le
    have hx : X ≤ four := le
    have k := mul_mono d (le_trans ((cert_true_iff R X d).mp pr) hx)
    rw [mul_comm R (inv d), mul_inv_cancel, mul_comm d] at k
    exact bad k
  | false =>
    apply Rat.not_le.mp
    intro le
    have hx : inv four ≤ X := le
    have k := mul_mono four (le_trans (mul_mono R hx) pr)
    rw [mul_comm R (inv four), mul_inv_cancel] at k
    exact bad k

def bit (y : PosRat) := decide (1 < y.val)

end PosRat

open PosRat

theorem separation {n : Nat} {R : PosRat} (h : bRun x gs = some s)
    (cap : gs.countP BGate.isCmp ≤ n)
    (peak : Peak (SlotStep PosRat) n (fun d => (four * d).val < R.val))
    {p : Nat} {b : Bool} (hp : s.out p = some b) :
    ∃ i X, (net x gs).ports.out p = some i ∧ i < (net x gs).rows.length ∧
      read (alg R) (net x gs).rows i = some X ∧
      (if b then 4 < X.val else X.val < (4 : Rat)⁻¹) := by
  obtain ⟨d, hd, ev⟩ := history R h
  obtain ⟨i, X, t, hi, hb, hv, _, ht, pr⟩ := hd.all_ports p b hp
  exact ⟨i, X, hi, hb, hv, gap pr (peak _ _ _ ev (by rwa [fee_count]) t ht)⟩

/-- A separate slot estimate and an observation guarantee for arithmetic
rows suffice. Neither premise refers to the Boolean answers. -/
theorem readout {n : Nat} {R B : PosRat} (h : bRun x gs = some s)
    (cap : gs.countP BGate.isCmp ≤ n)
    (peak : Peak (SlotStep PosRat) n (fun d => (B * d).val < R.val))
    (obs : Nat → Option PosRat)
    (accuracy : ∀ i X, read (alg R) (net x gs).rows i = some X →
      ∃ Y, obs i = some Y ∧ X ≤ B * Y ∧ Y ≤ B * X) (p : Nat) :
    (((net x gs).ports.out p).bind obs).map bit = s.out p := by
  obtain ⟨d, hd, ev⟩ := history R h
  have budget : (gs.map BGate.isCmp).countP id ≤ n := by rwa [fee_count]
  exact hd.readout obs (fun X Y => X ≤ B * Y ∧ Y ≤ B * X)
    (fun d => (B * d).val < R.val) bit accuracy (peak _ _ _ ev budget)
    (fun _ _ _ _ pr => separate pr) p

/-- An executable specification over exact positive rationals. The scale is
chosen from a comparison capacity, not from the evaluation or certificates. -/
def answer (n : Nat) (x : Nat → Bool) (gs : List BGate) (p : Nat) : Option Bool :=
  ((net x gs).sample (alg (scale (16 * (n + 1)))) p).map bit

theorem answer_correct {n : Nat} (h : bRun x gs = some s) (cap : gs.countP BGate.isCmp ≤ n) :
    answer n x gs = s.out := by
  funext p
  apply readout h cap (fallback_peak n) (read (alg (scale (16 * (n + 1)))) (net x gs).rows) _ p
  intro i X hi
  have oneFour : (one : PosRat) ≤ four := by change (1 : Rat) ≤ 4; decide
  have le := mul_mono X oneFour
  rw [mul_one, mul_comm X] at le
  exact ⟨X, hi, le, le⟩

theorem answer_prefix {n : Nat} {hs : List BGate} {u : Store Bool}
    (h : bRun x (gs ++ hs) = some s) (pre : bRun x gs = some u)
    (cap : (gs ++ hs).countP BGate.isCmp ≤ n) {p : Nat} (hp : p < 2 * gs.length) :
    answer n x (gs ++ hs) p = u.out p := by
  rw [answer_correct h cap]
  exact bRun_history pre h (by rwa [(bRun_iff_trace.mp pre).time])

#print axioms history
#print axioms all_ports
#print axioms PosRat.fallback_peak
#print axioms separation
#print axioms readout
#print axioms answer_correct
#print axioms answer_prefix

end CCV.Lift.Scalar
