import CCV.MixedOut.Base

namespace CCV.MixedOut

open MixedSchedule Sharing Words
open MixedSchedule.Readout (height work)
open Series (rounds)

variable {P n k z d w m N : Nat} {v : Trace} {p : Build Bus} {x : Word}

/-- Append unused literals, never truncating the original allocation. -/
private def padWord (N : Nat) (p : Build Bus) : Build Bus := fun z =>
  let c := p z
  ⟨c.size + (N - c.size), fun i => if i < c.size then c.gate i else .lit false, c.out⟩

private theorem padWord_size (h : (p z).size ≤ N) : (padWord N p z).size = N :=
  Nat.add_sub_of_le h

private theorem padWord_spec {D : Nat} (hm : m ≤ N) (hd : d ≤ D)
    (h : Spec v z p m (fun a => Rep v v.val (z+m) d w a x)) :
    Spec v z (padWord N p) N (fun a => Rep v v.val (z+N) D w a x) := by
  intro e
  have er : Reads v z (p z) m := by
    intro i hi hi'
    have he := e i (Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)) (Nat.lt_of_lt_of_le hi' hm)
    simpa only [padWord, ite_eq_left hi] using he
  obtain ⟨hs,hp,hr⟩ := h er
  refine ⟨padWord_size (hs ▸ hm), ?_, hr.mono (Nat.add_le_add_left hm z) hd⟩
  intro i _
  simp only [padWord]
  split
  · exact hp i ‹_›
  · exact True.intro

private def literals (w : Nat) (f : Nat → Bool) : Build Bus :=
  parB w 1 fun i => treeLitB (f i)

private theorem literals_spec (w : Nat) (f : Nat → Bool) :
    Spec v z (literals w f) w (fun a => Rep v v.val (z+w) d w a (fun i => .lit (f i))) := by
  have h : Spec v z (literals w f) (w*1)
      (fun a => Rep v v.val (z+w) d w a (fun i => .lit (f i))) := by
    unfold literals Rep
    apply Spec.par (fun i a => Bit v v.val (z+w) d a (.lit (f i)))
    intro i hi
    exact (treeLitB_spec (ρ := v.val) (f i)).map fun _ h => h.mono (by omega) (Nat.zero_le d)
  rwa [Nat.mul_one] at h

private theorem work_pos (P n k : Nat) : 0 < work P n k :=
  Nat.mul_pos (Nat.two_pow_pos _) (by omega)

private theorem sign_rep {a : Bus} (hw : 0 < w) (u : Nat) (h : Rep v v.val z d w a x) :
    Rep v v.val z d u (signWire w 0 a) (signPad w x) := by
  intro i _
  simp only [signWire, signPad, ite_eq_right (Nat.ne_of_gt hw)]
  exact h _ (by omega)

private def widen (w : Nat) (p : Build Bus) : Build Bus :=
  seqB p fun a => pureB (signWire w 0 a)

private theorem widen_spec (hw : 0 < w) (u : Nat)
    (h : Spec v z p m (fun a => Rep v v.val (z+m) d w a x)) :
    Spec v z (widen w p) m (fun a => Rep v v.val (z+m) d u a (signPad w x)) :=
  Spec.seq (m := 0) h fun _ ha => Spec.pure (sign_rep hw u ha)

private def binary (N : Nat) (p q : Build Bus) (op : Bus → Bus → Build Bus) : Build Bus :=
  padWord N (seqB p fun a => seqB q (op a))

def emit (P : Nat) {n : Nat} : {k : Nat} → Readout.Address n → Term n k → Build Bus
  | 0, addr, .input i => padWord (wordN P n 0) (pureB (signWire (width P n) 0 (addr i)))
  | 0, _, .num c _ => literals (work P n 0) fun i =>
      ((c : Int) % Series.radix (work P n 0)).toNat.testBit i
  | 0, _, .grid => literals (work P n 0) fun i => decide (i = bits P n)
  | k+1, addr, .lift x => padWord (wordN P n (k+1)) (widen (work P n k) (emit P addr x))
  | k+1, addr, .plus x y _ => binary (wordN P n (k+1)) (emit P addr x) (emit P addr y)
      fun a b => addB (height P n) (work P n (k+1))
        (signWire (work P n k) 0 a) (signWire (work P n k) 0 b)
  | k+1, addr, .minus x y _ => binary (wordN P n (k+1)) (emit P addr x) (emit P addr y)
      fun a b => subB (height P n) (work P n (k+1))
        (signWire (work P n k) 0 a) (signWire (work P n k) 0 b)
  | k+1, addr, .times x y _ => binary (wordN P n (k+1)) (emit P addr x) (emit P addr y)
      (sMulWordB (height P n) (work P n k))
  | k+1, addr, .sum x _ => padWord (wordN P n (k+1)) <|
      seqB (parB n (wordN P n k) fun i =>
        if hi : i < n then emit P addr (x ⟨i,hi⟩) else pureB (fun _ => 0)) fun a =>
      widen (work P n k + rounds n) (sSumWideB (height P n) (rounds n) (work P n k) n a)

private theorem lift_le (P n k : Nat) : wordN P n k ≤ wordN P n (k+1) := by
  rw [wordN, Nat.add_mul]
  omega

private theorem binary_le (h : m ≤ stepN P n k) :
    wordN P n k + (wordN P n k + m) ≤ wordN P n (k+1) := by
  rw [wordN, Nat.add_mul]
  omega

private theorem sum_le (P n k : Nat) :
    n * wordN P n k + sumWideN (height P n) (rounds n) (work P n k) ≤ wordN P n (k+1) := by
  rw [wordN, Nat.add_mul]
  simp only [stepN]
  omega

theorem emit_size (P : Nat) {n k : Nat} (addr : Readout.Address n) (x : Term n k) (z : Nat) :
    (emit P addr x z).size = wordN P n k := by
  induction x generalizing z with
  | input i => rw [emit]; exact padWord_size (Nat.zero_le _)
  | num | grid => rw [emit, wordN]; exact Nat.mul_one _
  | lift x ih =>
    rw [emit]
    apply padWord_size
    simp only [widen, seqB, pureB, Nat.add_zero, ih]
    exact lift_le ..
  | plus x y _ ihx ihy | minus x y _ ihx ihy | times x y _ ihx ihy =>
    rw [emit, binary]
    apply padWord_size
    simp only [seqB, ihx, ihy, addB_size, subB_size, sMulWordB_size]
    exact binary_le (by simp only [stepN]; omega)
  | sum =>
    rw [emit]
    apply padWord_size
    simp only [seqB, parB, widen, pureB, Nat.add_zero, sSumWideB_size]
    exact sum_le ..

private theorem depth_le {D : Nat} (h : D ≤ layerD P n) :
    d + wordD P n k + D ≤ d + wordD P n (k+1) := by
  rw [wordD, wordD, Nat.succ_mul]
  omega

private theorem later {addr : Readout.Address n} (h : Sources v z d P addr) (m : Nat) :
    Sources v (z+m) d P addr := fun i => (h i).mono (Nat.le_add_right ..) (Nat.le_refl _)

/-- The two child blocks are disjoint but start at the same input depth. -/
private theorem binary_spec {q : Build Bus} {op : Bus → Bus → Build Bus} {y t : Word} {D : Nat}
    (hn : m ≤ stepN P n k) (hd : D ≤ layerD P n)
    (hx : Spec v z p (wordN P n k) fun a =>
      Rep v v.val (z+wordN P n k) (d+wordD P n k) (work P n k) a x)
    (hy : Spec v (z+wordN P n k) q (wordN P n k) fun a =>
      Rep v v.val (z+wordN P n k+wordN P n k) (d+wordD P n k) (work P n k) a y)
    (hop : ∀ {b a c}, Rep v v.val b (d+wordD P n k) (work P n k) a x →
      Rep v v.val b (d+wordD P n k) (work P n k) c y →
      Spec v b (op a c) m fun r => Rep v v.val (b+m) (d+wordD P n k+D) (work P n (k+1)) r t) :
    Spec v z (binary (wordN P n (k+1)) p q op) (wordN P n (k+1)) fun r =>
      Rep v v.val (z+wordN P n (k+1)) (d+wordD P n (k+1)) (work P n (k+1)) r t := by
  refine padWord_spec (binary_le hn) (depth_le hd) ?_
  rw [← Nat.add_assoc z, ← Nat.add_assoc (z+wordN P n k)]
  exact Spec.seq hx fun _ ha => Spec.seq hy fun _ hc =>
    hop (ha.mono (Nat.le_add_right ..) (Nat.le_refl _)) hc

private theorem work_next (P n k : Nat) : work P n (k+1) = 2 * work P n k := by
  rw [work, Nat.pow_succ, Nat.mul_comm (2^k), Nat.mul_assoc, work]

theorem emit_spec : CompileLaw emit := by
  intro P n k v z d addr hs t
  induction t generalizing z with
  | input i =>
    rw [emit, Term.bus]
    refine padWord_spec (m := 0) (Nat.zero_le _) (Nat.le_add_right ..) (Spec.pure ?_)
    exact sign_rep (by unfold width; omega) _ (hs i)
  | num | grid =>
    rw [emit, Term.bus, wordN]
    exact literals_spec _ _
  | @lift k x ih =>
    rw [emit, Term.bus]
    exact padWord_spec (lift_le P n k) (depth_le (D := 0) (Nat.zero_le _))
      (widen_spec (work_pos ..) _ (ih hs))
  | @plus k x y _ ihx ihy =>
    rw [emit, Term.bus]
    refine binary_spec (m := addN (height P n) (work P n (k+1))) (D := addD (height P n))
      (by simp only [stepN]; omega) (by simp only [layerD]; omega) (ihx hs) (ihy (later hs _)) ?_
    intro _ _ _ ha hb
    exact addB_spec _ (sign_rep (work_pos ..) _ ha) (sign_rep (work_pos ..) _ hb)
  | @minus k x y _ ihx ihy =>
    rw [emit, Term.bus]
    refine binary_spec (m := subN (height P n) (work P n (k+1))) (D := subD (height P n))
      (by simp only [stepN]; omega) (by simp only [layerD]; omega) (ihx hs) (ihy (later hs _)) ?_
    intro _ _ _ ha hb
    exact subB_spec _ (sign_rep (work_pos ..) _ ha) (sign_rep (work_pos ..) _ hb)
  | @times k x y _ ihx ihy =>
    rw [emit, Term.bus]
    refine binary_spec (m := sMulWordN (height P n) (work P n k)) (D := timesD (height P n))
      (by simp only [stepN]; omega) (by simp only [layerD]; omega) (ihx hs) (ihy (later hs _)) ?_
    intro _ _ _ ha hb
    rw [work_next]
    exact sMulWordB_spec _ ha hb
  | @sum k x _ ih =>
    rw [emit, Term.bus]
    refine padWord_spec (sum_le P n k)
      (depth_le (D := sumWideD (height P n) (rounds n)) (by simp only [layerD]; omega)) ?_
    rw [← Nat.add_assoc z]
    let f (i : Nat) : Word :=
      if hi : i < n then ((x ⟨i,hi⟩).bus P addr).raw else fun _ => .lit false
    refine Spec.seq (parWords_spec (f := f) (ρ := v.val) (d := d+wordD P n k)
      (w := work P n k) ?_) ?_
    · intro i hi
      simp only [f, dite_eq_left hi]
      exact ih ⟨i,hi⟩ (later hs _)
    · intro a ha
      exact widen_spec (Nat.lt_of_lt_of_le (work_pos ..) (Nat.le_add_right ..)) _
        (sSumWideB_spec _ _ ha)

#print axioms emit_size
#print axioms emit_spec

end CCV.MixedOut
