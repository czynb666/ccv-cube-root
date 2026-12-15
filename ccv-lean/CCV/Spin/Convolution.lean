import CCV.Spin.Complete
import CCV.Spin.ActionLinear

namespace CCV.Spin.Box

open CCV.Ball

variable {L n : Nat} {V : Type} [Space V]

def vsum (f : Nat → V) : Nat → V
  | 0 => smulV 0 (f 0)
  | m+1 => addV (vsum f m) (f m)

theorem ip_vsum (t : V) (f : Nat → V) (m : Nat) :
    ip t (vsum f m) = total m (fun j => ip t (f j)) := by
  induction m with
  | zero => rw [vsum, ip_smul_right, Rat.zero_mul]; rfl
  | succ m ih => rw [vsum, ip_add_right, ih]; rfl

variable (R : Rep n V) (C : Nat → Mat n) (s : Mat n)

/-- `j` is the input slot. Reversing its index in C keeps the matrix on
    the left of its vector; the summand at j = k is the diagonal block. -/
def term (u : Box L V) (k j : Nat) : V :=
  smulV ((1/2 : Rat)^(k-j)) (R.op (C (k-j)) (read j u))

def conv (u : Box L V) (k : Nat) : V := vsum (term R C u k) (k+1)

def lift (u : Box L V) : Box L V := complete L (conv R C u) (R.op s (project u))

theorem project_lift (u : Box L V) : project (lift R C s u) = R.op s (project u) :=
  project_complete R ..

theorem read_lift {k : Nat} (hk : k ≤ L) (u : Box L V) :
    read k (lift R C s u) = conv R C u k := read_complete hk ..

theorem conv_split (u : Box L V) (k : Nat) :
    conv R C u k = addV (vsum (term R C u k) k) (R.op (C 0) (read k u)) := by
  rw [conv, vsum]
  congr 1
  apply R.ext; intro t
  rw [term, Nat.sub_self, Rat.pow_zero, ip_smul_right, Rat.one_mul]

theorem lift_column {k : Nat} (hk : k ≤ L) (z : V) :
    read k (lift R C s (single (L := L) 0 z)) = smulV ((1/2 : Rat)^k) (R.op (C k) z) := by
  rw [read_lift R C s hk, conv]
  apply R.ext; intro t
  rw [ip_vsum, total_point _ 0 _ (by
    intro j hj he
    have hjL : j ≤ L := by omega
    rw [term, read_single hjL, ite_eq_right he, ip_smul_right, R.op_sa, ip_smul_right,
      Rat.zero_mul, Rat.mul_zero]), ite_eq_left (by omega), term, read_single (Nat.zero_le _),
    ite_eq_left rfl, Nat.sub_zero]

theorem lift_star (L : Nat) (z : V) : lift R C s (star (L := L) z) = star (R.op s z) := by
  apply ext_project R
  · intro k hk
    rw [read_lift R C s hk, read_star hk, conv]
    apply R.ext; intro t
    rw [ip_vsum, total_point _ (k+1) _ (by
      intro j hj _
      have hjL : j ≤ L := by omega
      rw [term, read_star hjL, ip_smul_right, R.op_sa, ip_smul_right, Rat.zero_mul,
        Rat.mul_zero]), ite_eq_right (Nat.lt_irrefl _), ip_smul_right, Rat.zero_mul]
  · rw [project_lift, project_star R, project_star R, R.op_smulV]

def tests (L : Nat) (A : Mat n) : SlotTests L (diag (L := L) (R.op A)) (lift R C s)
    (R.op A) (fun k => R.op (C k)) (R.op s) :=
  (probes R L).toSlotTests (R.op_sa A) (diagonal _)
    (fun _ hk z => lift_column R C s hk z)
    (fun z => congrArg extra (lift_star R C s L z)) (project_lift R C s)

theorem readout {A : Mat n} {l D : Rat}
    (h : InBall l (diag (L := L) (R.op A)) (lift R C s))
    (hl : 5/12 ≤ l) (ha : PSD (R.op A)) (hu : Upper D (R.op A)) :
    Sandwich l (R.op A) (R.op s) ∧ Sandwich l (R.op A) (R.op (C 0)) ∧
    (∀ k, 0 < k → k ≤ L → Err (D * 2^k) (R.op (C k))) ∧
    Near (4 * D * (1/4)^(L+1)) (R.op s) (eval8 (L+1) (fun k => R.op (C k))) :=
  (tests R C s L A).readout h ((layout L V).sa (diagonal _) (R.op_sa A)) hl ha hu

#print axioms project_lift
#print axioms conv_split
#print axioms lift_column
#print axioms lift_star
#print axioms tests
#print axioms readout

end CCV.Spin.Box
