import CCV.SeriesDag.Select

namespace CCV.SeriesDag.Dynamic
open Sharing Series Mantissa

def left (m : Nat) : Row → Nat
  | .avg a _ => a
  | _ => m

def right (m : Nat) : Row → Nat
  | .avg _ c => c
  | _ => m

def rates (B : Nat) (Y : Defect.Values) : IMat := fun a c =>
  encode B (Defect.quant B (Defect.theta (1/2) (Y a) (Y c)))

def routeB (B m : Nat) (p : Pins) (z : Bus) (A : Matrix) (i : Nat) : Build Bus :=
  seqB (parB m (pickN B m) (fun a => pickB B m (p.rhs i) z (A a)))
    (pickB B m (p.lhs i) z)

def routeN (B m : Nat) := m * pickN B m + pickN B m
def routeD (B m : Nat) := pickD B m + pickD B m

variable {v : Trace} {ρ : Env} {b d B m i j : Nat} {p : Pins} {z : Bus} {A : Matrix}
  {G : Defect.Net} {Y : Defect.Values} {U : Lines}

private theorem lhs_eq (r : Row) (hj : j < m) : isLhs r j = decide (left m r = j) := by
  cases r <;> first | rfl | simp [isLhs, left, Nat.ne_of_gt hj]

private theorem rhs_eq (r : Row) (hj : j < m) : isRhs r j = decide (right m r = j) := by
  cases r <;> first | rfl | simp [isRhs, right, Nat.ne_of_gt hj]

private theorem weight_eq (hg : Defect.Ordered G m) (hh : Half G m) (hi : i < m)
    (B : Nat) (Y : Defect.Values) :
    weightCodes B (Defect.weights G B Y) i = pick m (left m (layout G i))
      (fun a => pick m (right m (layout G i)) (rates B Y a)) := by
  have hv := hg i hi
  unfold weightCodes Defect.weights layout importRows Defect.shapes
  cases e : G i with
  | src t => cases t <;> simp [Defect.Gate.weight, Defect.Gate.shape, importRow, pick, left, encode_zero]
  | recip => simp [Defect.Gate.weight, Defect.Gate.shape, importRow, pick, left, encode_zero]
  | avg a c t =>
    rw [e,Defect.Gate.Valid] at hv
    rw [hh i hi a c t e]
    change rates B Y a c = pick m a (fun a => pick m c (rates B Y a))
    rw [pick, ite_eq_left (Nat.lt_trans hv.1 hi), pick, ite_eq_left (Nat.lt_trans hv.2.1 hi)]

theorem route_spec (hg : Defect.Ordered G m) (hh : Half G m) (hi : i < m)
    (hp : Knows v ρ b d m p (layout G)) (hz : Code v ρ b d B z 0)
    (ha : ∀ a, a < m → Codes v ρ b d B m (A a) (rates B Y a)) :
    Spec v b (routeB B m p z A i) (routeN B m) (fun r =>
      Code v ρ (b+routeN B m) (d+routeD B m) B r (weightCodes B (Defect.weights G B Y) i)) := by
  rw [routeB, routeN, routeD, ← Nat.add_assoc b, ← Nat.add_assoc d, weight_eq hg hh hi]
  refine Spec.seq (parCodes (ρ := ρ) (B := B) (d := d+pickD B m)
    (x := fun a => pick m (right m (layout G i)) (rates B Y a)) ?_) ?_
  · intro a ha'
    have hb := Nat.le_add_right b (a*pickN B m)
    refine pick_spec ?_ (hz.mono hb (Nat.le_refl _))
      (fun c hc => (ha a ha' c hc).mono hb (Nat.le_refl _))
    intro j hj
    rw [← rhs_eq _ hj]
    exact (hp.rhs i hi j hj).mono hb (Nat.le_refl _)
  · intro u hu
    refine pick_spec ?_ (hz.mono (Nat.le_add_right _ _) (Nat.le_add_right _ _)) hu
    intro j hj
    rw [← lhs_eq _ hj]
    exact (hp.lhs i hi j hj).mono (Nat.le_add_right _ _) (Nat.le_add_right _ _)

/-- One quantizer per ordered pair, shared across all consumers. Both inputs
    are actual positive aligned rows, even on unselected branches. -/
def pairsB (m B j : Nat) (u : Lines) : Build Matrix :=
  let w := alignWidth B j
  parB m (m*thetaN w B) (fun a => parB m (thetaN w B) (fun c => thetaB w B (u a) (u c)))

def pairsN (m B j : Nat) := m * (m*thetaN (alignWidth B j) B)

theorem pairs_spec (h : ∀ a, a < m → Aligned v ρ b d B j (U a) (Y a)) :
    Spec v b (pairsB m B j U) (pairsN m B j) (fun A =>
      ∀ a, a < m → Codes v ρ (b+pairsN m B j) (d+thetaD (alignWidth B j) B) B m (A a) (rates B Y a)) := by
  let t := thetaN (alignWidth B j) B
  let D := d+thetaD (alignWidth B j) B
  dsimp only [pairsB, pairsN, Codes]
  refine Spec.par (k := m) (n := m*t) (fun a r => Codes v ρ (b+pairsN m B j) D B m r (rates B Y a)) ?_
  intro a ha
  refine Spec.par (k := m) (n := t) (fun c r => Code v ρ (b+pairsN m B j) D B r (rates B Y a c)) ?_
  intro c hc
  have hb : b ≤ b+a*(m*t)+c*t := by omega
  apply (half_spec ((h a ha).mono hb (Nat.le_refl _)) ((h c hc).mono hb (Nat.le_refl _))).map
  exact fun _ hr => hr.mono (Nat.le_trans (end_lane hc _ t) (end_lane ha b (m*t))) (Nat.le_refl _)

#print axioms route_spec
#print axioms pairs_spec

end CCV.SeriesDag.Dynamic
