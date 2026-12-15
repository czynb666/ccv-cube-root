import CCV.Registers.Language

namespace CCV.Registers.Recipes

variable {d n w : Nat} {s : Bank d}

private theorem read_here {j : Fin d} {v : Nat} : put s j v j = v := by simp [put]

private theorem read_other {i j : Fin d} {v : Nat} (h : i ≠ j) : put s j v i = s i := by
  simp [put, h]

private theorem read_arg {x : Arg d} {i : Fin d} {v : Nat} (h : x ≠ .reg i) :
    x.val n (put s i v) = x.val n s := by
  cases x <;> simp_all [Arg.val, put]

private theorem restore {j : Fin d} : put s j (s j) = s := by
  funext i
  by_cases h : i = j <;> simp [put, h]

/-- Remove a cleared scratch register from a postcondition when it started clean. -/
theorem put_zero {j : Fin d} (h : s j = 0) : put s j 0 = s := by
  rw [← h, restore]

private theorem overwrite {j : Fin d} {a b : Nat} : put (put s j a) j b = put s j b := by
  funext i
  by_cases h : i = j <;> simp [put, h]

private theorem exchange {i j : Fin d} {a b : Nat} (h : i ≠ j) :
    put (put s i a) j b = put (put s j b) i a := by
  funext k
  by_cases e : k = i <;> simp [put, e, h]

private theorem load (j : Fin d) (x : Arg d) (h : x.val n s < 2^w) :
    Runs n w (.set j x) s (put s j (x.val n s)) := .add h

private theorem clear (j : Fin d) : Runs n w (.set j .zero) s (put s j 0) :=
  .add (Nat.two_pow_pos w)

private def countDown (t : Fin d) (body : Stmt d) : Stmt d :=
  .loop .zero (.reg t) (.seq body (.dec t))

/-- At iteration `i` the accumulator is `f i` and the counter is `k - i`.
    The body may use scratch registers, provided it restores them. -/
private theorem countDown_runs {j t : Fin d} {body : Stmt d} (hjt : j ≠ t)
    (s : Bank d) (f : Nat → Nat) (k : Nat)
    (step : ∀ i, i < k → let u := put (put s t (k - i)) j (f i)
      Runs n w body u (put u j (f (i+1)))) :
    Runs n w (countDown t body) (put (put s t k) j (f 0)) (put (put s t 0) j (f k)) := by
  suffices ∀ left i, i + left = k → Runs n w (countDown t body)
      (put (put s t left) j (f i)) (put (put s t 0) j (f k)) from this k 0 (Nat.zero_add k)
  intro left
  induction left with
  | zero =>
    intro i hi
    have e : i = k := by omega
    subst i
    exact .stop (by simp [Arg.val, put, hjt.symm])
  | succ left ih =>
    intro i hi
    have h := step i (by omega)
    rw [show k - i = left + 1 by omega] at h
    refine .more (by simp [Arg.val, put, hjt.symm]) (.seq h ?_) (ih (i+1) (by omega))
    rw [overwrite]
    let u := put (put s t (left+1)) j (f (i+1))
    have dec : Runs n w (.dec t) u (put u t (u t - 1)) := .sub
    unfold u at dec
    rw [read_other hjt.symm, read_here, Nat.succ_sub_one, exchange hjt, overwrite] at dec
    exact dec

/-- Add `x * s t` to register `j`, consuming `t`. -/
def mulAdd (j t : Fin d) (x : Arg d) : Stmt d :=
  countDown t (.add j (.reg j) x false)

theorem mulAdd_runs (j t : Fin d) (x : Arg d) (hjt : j ≠ t)
    (hxj : x ≠ .reg j) (hxt : x ≠ .reg t) (h : s j + x.val n s * s t < 2^w) :
    Runs n w (mulAdd j t x) s (put (put s t 0) j (s j + x.val n s * s t)) := by
  let f := fun i => s j + x.val n s * i
  have step (i : Nat) (hi : i < s t) :
      let u := put (put s t (s t - i)) j (f i)
      Runs n w (.add j (.reg j) x false) u (put u j (f (i+1))) := by
    intro u
    have e : u j + x.val n u = f (i+1) := by
      simp only [u, read_here, read_arg hxj, read_arg hxt, f, Nat.mul_succ, Nat.add_assoc]
    have hf : f (i+1) < 2^w :=
      Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_left _ hi)) h
    rw [← e] at hf ⊢
    exact .add hf
  have p := countDown_runs hjt s f (s t) step
  rw [show f 0 = s j by simp [f], restore, restore] at p
  exact p

/-- `y` is sampled before either write, so it may alias `j`, `t`, or `x`.
    Only the repeated addend `x` must be independent of both destinations. -/
def mul (j t : Fin d) (x y : Arg d) : Stmt d :=
  .seq (.set t y) (.seq (.set j .zero) (mulAdd j t x))

theorem mul_runs (j t : Fin d) (x y : Arg d) (hjt : j ≠ t)
    (hxj : x ≠ .reg j) (hxt : x ≠ .reg t)
    (hy : y.val n s < 2^w) (h : x.val n s * y.val n s < 2^w) :
    Runs n w (mul j t x y) s (put (put s t 0) j (x.val n s * y.val n s)) := by
  refine .seq (load t y hy) (.seq (clear j) ?_)
  let u := put (put s t (y.val n s)) j 0
  have e : u j + x.val n u * u t = x.val n s * y.val n s := by
    simp only [u, read_here, read_other hjt.symm, read_arg hxj, read_arg hxt, Nat.zero_add]
  have p := mulAdd_runs (n := n) (w := w) (s := u) j t x hjt hxj hxt (by rw [e]; exact h)
  have z : put u t 0 = put (put s t 0) j 0 := by
    unfold u
    rw [exchange hjt, overwrite]
  rw [e, z, overwrite] at p
  exact p

private theorem powers_fit {a b i : Nat} (hb : b < 2^w) (h : a^b < 2^w) (hi : i ≤ b) :
    a^i < 2^w := by
  by_cases ha : 0 < a
  · exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_right ha hi) h
  cases i with
  | zero =>
    rw [Nat.pow_zero]
    by_cases he : b = 0
    · rwa [he, Nat.pow_zero] at h
    · omega
  | succ i =>
    rw [Nat.pow_succ, show a = 0 by omega, Nat.mul_zero]
    exact Nat.two_pow_pos w

/-- Variable exponent. `t` counts powers, `m` counts additions within one
    multiplication. The exponent is read before overwriting any register. -/
def pow (j t m : Fin d) (x y : Arg d) : Stmt d :=
  .seq (.set t y) (.seq (.set m .zero) (.seq (.add j .zero .zero true)
    (countDown t (mul j m x (.reg j)))))

theorem pow_runs (j t m : Fin d) (x y : Arg d) (hjt : j ≠ t) (hjm : j ≠ m) (htm : t ≠ m)
    (hxj : x ≠ .reg j) (hxt : x ≠ .reg t) (hxm : x ≠ .reg m)
    (hy : y.val n s < 2^w) (h : x.val n s ^ y.val n s < 2^w) :
    Runs n w (pow j t m x y) s (put (put (put s m 0) t 0) j (x.val n s ^ y.val n s)) := by
  let f := fun i => x.val n s ^ i
  have step (i : Nat) (hi : i < y.val n s) :
      let u := put (put (put s m 0) t (y.val n s - i)) j (f i)
      Runs n w (mul j m x (.reg j)) u (put u j (f (i+1))) := by
    intro u
    have clean : u m = 0 := by simp [u, put, hjm.symm, htm.symm]
    have val : x.val n u = x.val n s := by
      simp only [u, read_arg hxj, read_arg hxt, read_arg hxm]
    have e : x.val n u * (Arg.reg j).val n u = f (i+1) := by
      rw [val, Arg.val, show u j = f i from read_here, Nat.mul_comm]
      exact (Nat.pow_succ _ _).symm
    have prev : (Arg.reg j).val n u < 2^w := by
      rw [Arg.val, show u j = f i from read_here]
      exact powers_fit hy h (Nat.le_of_lt hi)
    have p := mul_runs j m x (.reg j) hjm hxj hxm prev (by rw [e]; exact powers_fit hy h hi)
    rw [put_zero clean, e] at p
    exact p
  have loop := countDown_runs hjt (put s m 0) f (y.val n s) step
  have one : 1 < 2^w := powers_fit hy h (Nat.zero_le _)
  refine .seq (load t y hy) (.seq (clear m) ?_)
  rw [exchange htm]
  exact .seq (.add one) loop

/-- Strict comparison handles all but the possible last exact subtraction.
    A zero divisor skips both tests, agreeing with `Nat.div` and `Nat.mod`. -/
private def reduce (r : Fin d) (y : Arg d) (body : Stmt d) : Stmt d :=
  .branch .zero y
    (.seq (.loop y (.reg r) body) (.branch (.reg r) y .skip body)) .skip

/-- `bank i v` represents `i` subtractions and residual `v`. The quotient
    need not be materialized: the remainder-only program ignores `i`. -/
private theorem reduce_runs (r : Fin d) (y : Arg d) (body : Stmt d) (a b : Nat)
    (bank : Nat → Nat → Bank d)
    (hr : ∀ i v, bank i v r = v) (hy : ∀ i v, y.val n (bank i v) = b)
    (step : ∀ i v, i < a / b → Runs n w body (bank i (v+b)) (bank (i+1) v)) :
    Runs n w (reduce r y body) (bank 0 a) (bank (a/b) (a%b)) := by
  by_cases hb : 0 < b
  · refine .yes (by change 0 < y.val n _; rw [hy]; exact hb) ?_
    have loop (k : Nat) : ∀ i, i + k = a/b →
        Runs n w (.seq (.loop y (.reg r) body) (.branch (.reg r) y .skip body))
          (bank i (a%b + b*k)) (bank (a/b) (a%b)) := by
      induction k with
      | zero =>
        intro i hi
        rw [Nat.mul_zero, Nat.add_zero, show i = a/b from hi]
        have lt : bank (a/b) (a%b) r < y.val n (bank (a/b) (a%b)) := by
          rw [hr, hy]
          exact Nat.mod_lt a hb
        exact .seq (.stop (Nat.le_of_lt lt)) (.yes lt .skip)
      | succ k ih =>
        intro i hi
        rw [Nat.mul_succ, ← Nat.add_assoc]
        let v := a%b + b*k
        have act := step i v (by omega)
        by_cases hv : v = 0
        · have eq : bank i (v+b) r = y.val n (bank i (v+b)) := by
            rw [hr, hy, hv, Nat.zero_add]
          refine .seq (.stop (Nat.le_of_eq eq)) (.no (Nat.le_of_eq eq.symm) ?_)
          have hk : k = 0 := by
            by_cases h : k = 0
            · exact h
            have := Nat.mul_pos hb (Nat.pos_of_ne_zero h)
            unfold v at hv
            omega
          have last : bank (i+1) v = bank (a/b) (a%b) := by
            rw [show i+1 = a/b by omega]
            simp [v, hk]
          rw [last] at act
          exact act
        · have lt : y.val n (bank i (v+b)) < bank i (v+b) r := by
            rw [hr, hy]
            omega
          cases ih (i+1) (by omega) with
          | seq tail finish => exact .seq (.more lt act tail) finish
    have p := loop (a/b) 0 (Nat.zero_add _)
    rw [Nat.mod_add_div] at p
    exact p
  · have hz : b = 0 := by omega
    rw [hz, Nat.div_zero, Nat.mod_zero]
    exact .no (by change y.val n _ ≤ 0; rw [hy, hz]; exact Nat.le_refl _) .skip

private theorem subtract (r : Fin d) (y : Arg d) (v : Nat) (h : s r = v + y.val n s) :
    Runs n w (.sub r (.reg r) y false) s (put s r v) := by
  have p : Runs n w (.sub r (.reg r) y false) s (put s r (s r - y.val n s)) := .sub
  rw [h, Nat.add_sub_cancel] at p
  exact p

private theorem bump {q : Fin d} {i : Nat} (h : i+1 < 2^w) :
    Runs n w (.inc q) (put s q i) (put s q (i+1)) := by
  have h' : put s q i q + 1 < 2^w := by rw [read_here]; exact h
  have p : Runs n w (.inc q) (put s q i) (put (put s q i) q (put s q i q + 1)) := .add h'
  rw [read_here, overwrite] at p
  exact p

/-- Quotient in `q` and remainder in `r`, with no additional scratch space.
    The dividend may be either output register. -/
def divMod (q r : Fin d) (x y : Arg d) : Stmt d :=
  .seq (.set r x) (.seq (.set q .zero)
    (reduce r y (.seq (.sub r (.reg r) y false) (.inc q))))

theorem divMod_runs (q r : Fin d) (x y : Arg d) (hqr : q ≠ r)
    (hyq : y ≠ .reg q) (hyr : y ≠ .reg r) (hx : x.val n s < 2^w) :
    Runs n w (divMod q r x y) s
      (put (put s r (x.val n s % y.val n s)) q (x.val n s / y.val n s)) := by
  refine .seq (load r x hx) (.seq (clear q) ?_)
  refine reduce_runs r y _ (x.val n s) (y.val n s) (fun i v => put (put s r v) q i) ?_ ?_ ?_
  · intro i v
    rw [read_other hqr.symm, read_here]
  · intro i v
    rw [read_arg hyq, read_arg hyr]
  · intro i v hi
    let u := put (put s r (v + y.val n s)) q i
    have sub := subtract (n := n) (w := w) (s := u) r y v (by
      simp only [u, read_other hqr.symm, read_here, read_arg hyq, read_arg hyr])
    have e : put u r v = put (put s r v) q i := by
      unfold u
      rw [exchange hqr, overwrite]
    rw [e] at sub
    exact .seq sub (bump (Nat.lt_of_le_of_lt (Nat.le_trans hi (Nat.div_le_self _ _)) hx))

/-- Quotient only; the remainder register is cleared for reuse. -/
def div (q r : Fin d) (x y : Arg d) : Stmt d :=
  .seq (divMod q r x y) (.set r .zero)

theorem div_runs (q r : Fin d) (x y : Arg d) (hqr : q ≠ r)
    (hyq : y ≠ .reg q) (hyr : y ≠ .reg r) (hx : x.val n s < 2^w) :
    Runs n w (div q r x y) s (put (put s r 0) q (x.val n s / y.val n s)) := by
  refine .seq (divMod_runs q r x y hqr hyq hyr hx) ?_
  have p := clear (n := n) (w := w)
    (s := put (put s r (x.val n s % y.val n s)) q (x.val n s / y.val n s)) r
  rw [exchange hqr, overwrite] at p
  exact p

/-- Remainder only, with a single writable register (possibly the dividend). -/
def mod (r : Fin d) (x y : Arg d) : Stmt d :=
  .seq (.set r x) (reduce r y (.sub r (.reg r) y false))

theorem mod_runs (r : Fin d) (x y : Arg d) (hyr : y ≠ .reg r) (hx : x.val n s < 2^w) :
    Runs n w (mod r x y) s (put s r (x.val n s % y.val n s)) := by
  refine .seq (load r x hx) ?_
  refine reduce_runs r y _ (x.val n s) (y.val n s) (fun _ v => put s r v) ?_ ?_ ?_
  · intro i v; exact read_here
  · intro i v; exact read_arg hyr
  · intro i v _
    have p := subtract (n := n) (w := w) (s := put s r (v + y.val n s)) r y v
      (by rw [read_here, read_arg hyr])
    rw [overwrite] at p
    exact p

#print axioms mulAdd_runs
#print axioms mul_runs
#print axioms pow_runs
#print axioms divMod_runs
#print axioms div_runs
#print axioms mod_runs

end CCV.Registers.Recipes
