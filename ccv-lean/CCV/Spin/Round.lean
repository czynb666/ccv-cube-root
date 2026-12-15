import CCV.Spin.Grid
import CCV.Spin.Bounds
import CCV.Spin.Convolution
import CCV.Ball.Rounding

namespace CCV.Spin

open CCV.Ball

variable {m n L g : Nat} {V : Type} [Space V]

theorem Rep.q_weighted (R : Rep n V) (E : Fin n → Mat n) (w : Z n) (v : V) :
    q (R.op (weighted E w)) v = Four.sum (fun i => w i * q (R.op (E i)) v) := by
  suffices ∀ (is : List (Fin n)) (A : Mat n),
      q (R.op (is.foldl (fun s i => Spin.add s (scl (w i) (E i))) A)) v =
        q (R.op A) v + Four.sumOn (fun i => w i * q (R.op (E i)) v) is by
    rw [weighted, this, R.q_scalar, Rat.zero_mul, Rat.zero_add, Four.sum]
  intro is
  induction is with
  | nil => intro A; rw [List.foldl_nil, Four.sumOn, Rat.add_zero]
  | cons i is ih => intro A; rw [List.foldl_cons, ih, R.q_add, R.q_scl, Four.sumOn, Rat.add_assoc]

theorem centered_expansion {A : Mat n} (h : Centered A) :
    add (scalar A.a) (weighted G A.z) = A := by
  apply Mat.ext
  · simp only [add, scalar, weighted_a, G, Rat.mul_zero, Four.sum_const, Rat.add_zero]
  · intro j
    change 0 + (weighted G A.z).z j = _
    rw [Rat.zero_add, weighted_z]; exact sum_normal_expansion j h

namespace Grid

def index (m i : Nat) : Fin (m+1) := if h : i ≤ m then ⟨i, Nat.lt_succ_of_le h⟩ else Fin.last m

private theorem total_head (n : Nat) (f : Nat → Rat) :
    total (n+1) f = f 0 + total n (fun i => f (i+1)) := by
  induction n with
  | zero => simp only [total, Rat.zero_add, Rat.add_zero]
  | succ n ih =>
    change total (n+1) f + f (n+1) = _
    rw [ih, Rat.add_assoc]; rfl

theorem sum_total (z : Z n) (f : Nat → Rat) (h : ∀ i : Fin n, z i = f i.val) :
    Four.sum z = total n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    have e : Four.sum z = z 0 + Four.sum (fun i : Fin n => z i.succ) := by
      unfold Four.sum
      rw [List.finRange_succ, Four.sumOn]
      congr 1
      induction List.finRange n with
      | nil => rfl
      | cons i is ih => rw [List.map_cons, Four.sumOn, Four.sumOn, ih]
    rw [e, h, total_head, ih _ (fun i => f (i+1)) (fun i => h i.succ)]
    rfl

private theorem omit_last {z : Z (m+1)} (h : Four.sum z = 0) (f : Fin (m+1) → Rat) :
    Four.sum (fun i => z i * f i) =
    total m (fun i => z (index m i) * (f (index m i) - f (index m m))) := by
  let y := f (index m m)
  have e : Four.sum (fun i => z i * (f i - y)) = Four.sum (fun i => z i * f i) := by
    rw [show (fun i => z i * (f i - y)) = (fun i => z i * f i - y * z i) from
      funext fun i => by grind, Four.sum_sub, Four.sum_mul, h, Rat.mul_zero]
    grind
  rw [← e, sum_total _ (fun i => z (index m i) * (f (index m i) - y)) (by
    intro i
    rw [show index m i.val = i by simp only [index, dite_eq_left (Nat.le_of_lt_succ i.isLt)]]),
    total]
  dsimp only [y]
  rw [Rat.sub_self, Rat.mul_zero, Rat.add_zero]

variable (R : Rep (m+1) V) (A : Mat (m+1))

theorem expansion (hc : Centered A) (v : V) :
    q (R.op A) v = A.a * N v + total m (fun i => A.z (index m i) *
      (q (R.op (G (index m i))) v - q (R.op (G (index m m))) v)) := by
  have h := congrArg (fun X => q (R.op X) v) (centered_expansion hc).symm
  exact h.trans (by rw [R.q_add, R.q_scalar, R.q_weighted, omit_last hc])

def rounding (hn : 2 ≤ m+1) (hg : 0 < g) (hc : Centered A) :
    Rounding m (1 / (g : Rat)) (R.op (rounded g A)) (R.op A) where
  scalar := (rounded g A).a - A.a
  coord i := (rounded g A).z (index m i) - A.z (index m i)
  G i := R.op (Spin.G (index m i))
  scalar_half := half hg A.a
  coord_half i hi := by
    have hk : (index m i).val < m := by
      simp only [index, dite_eq_left (Nat.le_of_lt hi)]; exact hi
    rw [rounded_coord g A _ hk]
    exact half hg _
  unit i _ := R.G_err hn _
  expand v := by
    rw [← R.q_sub]
    exact expansion R _ ((rounded_centered g A).sub hc) v

theorem rounded_bound (hn : 2 ≤ m+1) (hg : 0 < g) (hc : Centered A) :
    Near (((↑(m+1) : Rat) - 1/2)*(1 / (g : Rat))) (R.op (rounded g A)) (R.op A) :=
  (rounding R A hn hg hc).bound

end Grid

/-- Exact rational polynomial evaluation before any rounding. -/
def eval (C : Nat → Mat n) : Nat → Mat n
  | 0 => scalar 0
  | j+1 => add (eval C j) (scl ((1/8 : Rat)^j) (C j))

theorem eval_centered (C : Nat → Mat n) {M : Nat} (h : ∀ i, i < M → Centered (C i)) :
    Centered (eval C M) := by
  induction M with
  | zero => exact centered_scalar 0
  | succ M ih => exact (ih (fun i hi => h _ (by omega))).add ((h M (by omega)).scl _)

theorem Rep.op_eval (R : Rep n V) (C : Nat → Mat n) (M : Nat) :
    R.op (eval C M) = eval8 M (fun i => R.op (C i)) := by
  induction M with
  | zero => exact funext (R.op_scalar 0)
  | succ M ih => funext v; rw [eval, R.op_add, R.op_scl, ih, eval8]

theorem Box.rounded_tail (R : Rep (m+1) V) (C : Nat → Mat (m+1)) (A s : Mat (m+1))
    {D l : Rat} (hn : 2 ≤ m+1) (hg : 0 < g) (hc : ∀ i, i < L+1 → Centered (C i))
    (h : InBall l (Box.diag (L := L) (R.op A)) (Box.lift R C s))
    (hl : 5/12 ≤ l) (ha : PSD (R.op A)) (hu : Upper D (R.op A))
    (ht : 4 * D * (1/4)^(L+1) ≤ 1 / (g : Rat)) :
    Near (2*(↑(m+1) : Rat)*(1 / (g : Rat))) (R.op (Grid.rounded g (eval C (L+1)))) (R.op s) := by
  have tail := (Box.readout R C s h hl ha hu).2.2.2
  rw [← R.op_eval] at tail
  exact (Grid.rounding R _ hn hg (eval_centered C hc)).with_tail
    (Rat.le_of_lt (reciprocal_pos (Rat.natCast_pos.mpr hg))) ht tail

#print axioms centered_expansion
#print axioms Grid.rounding
#print axioms Grid.rounded_bound
#print axioms Rep.op_eval
#print axioms Box.rounded_tail

end CCV.Spin
