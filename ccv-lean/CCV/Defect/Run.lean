import CCV.Defect.Local
import CCV.Defect.Propagate
import CCV.Defect.Trunc

namespace CCV.Defect

def productAt (G : Net) (B : Nat) (P : Values → Values) (y : Values) : Values :=
  let p := P (weights G B y)
  fun v => y v * p v

def advance (G : Net) (B : Nat) (P : Values → Values) (y : Values) : Values :=
  let x := productAt G B P y
  fun v => truncSig B (x v)

/-- The precision stays fixed during all iterations. There is no proof table in the state. -/
def run (G : Net) (B : Nat) (P : Values → Values) : Nat → Values
  | 0 => ones
  | j+1 => advance G B P (run G B P j)

variable {G : Net} {m v B : Nat} {P : Values → Values} {y : Values}

theorem one_round (hg : Ordered G m) (hp : Pointwise G m B P) (hb : 1 ≤ B)
    (hu : tau B ≤ 1 / 32) (hy : Positive y m) :
    Positive (advance G B P y) m ∧
    ∃ s, ∀ v, v < m → RowUpdate B y (advance G B P y) s v (G v) := by
  obtain ⟨s, hs⟩ := hp (weights G B y) (fun _ hv => weights_range hg hy B hv)
  have hprod : Positive (productAt G B P y) m := fun v hv =>
    Rat.mul_pos (hy v hv) ((hs v hv).2.poly_pos hu)
  refine ⟨fun v hv => truncSig_pos hb (hprod v hv), s, ?_⟩
  intro v hv
  obtain ⟨eq, tail⟩ := hs v hv
  exact ⟨eq, tail.lo, tail.hi, tail.multiplier hu (hy v hv)
    (truncSig_lower hb (hprod v hv)) (truncSig_le hb (hprod v hv))⟩

theorem run_pos (hg : Ordered G m) (hp : Pointwise G m B P) (hb : 1 ≤ B)
    (hu : tau B ≤ 1 / 32) (j : Nat) : Positive (run G B P j) m := by
  induction j with
  | zero => exact fun _ _ => (by change (0 : Rat) < 1; decide)
  | succ n ih => exact (one_round hg hp hb hu ih).1

theorem run_change (hg : Ordered G m) (hp : Pointwise G m B P) (hb : 1 ≤ B)
    (hu : tau B ≤ 1 / 32) (j : Nat) (hv : v < m) :
    E (18 * tau B) (localRatio G (j+1) (run G B P (j+1)) v /
      localRatio G j (run G B P j) v) 1 := by
  have hy := run_pos hg hp hb hu j
  obtain ⟨hz, s, rows⟩ := one_round hg hp hb hu hy
  exact local_budget18 hg hy hz rows j hv

theorem run_local (hg : Ordered G m) (hp : Pointwise G m B P) (hb : 1 ≤ B)
    (hu : tau B ≤ 1 / 32) (h : Nat) (hv : v < m) :
    E ((h : Rat) * (18 * tau B)) (localRatio G h (run G B P h) v) 1 :=
  temporal (d := fun j => localRatio G j (run G B P j) v) (local_start G v)
    (fun j _ => local_pos hg (run_pos hg hp hb hu j) j hv)
    (fun j _ => run_change hg hp hb hu j hv)

/-- Only this last step propagates accumulated errors through the DAG. -/
theorem run_global (hg : Ordered G m) (hp : Pointwise G m B P) (hb : 1 ≤ B)
    (hu : tau B ≤ 1 / 32) (h : Nat) (hv : v < m) :
    E ((m : Rat) * ((h : Rat) * (18 * tau B))) (exactAt G h m v) (run G B P h v) :=
  dag_once hg (run_pos hg hp hb hu h)
    (Rat.mul_nonneg Rat.natCast_nonneg (Rat.mul_nonneg (by decide) (Rat.le_of_lt (binary_pos B))))
    (fun _ hi => run_local hg hp hb hu h hi) v hv

#print axioms run
#print axioms one_round
#print axioms run_pos
#print axioms run_change
#print axioms run_local
#print axioms run_global

end CCV.Defect
