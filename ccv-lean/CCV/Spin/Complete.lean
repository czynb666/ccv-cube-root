import CCV.Spin.Slots

namespace CCV.Spin.Box

open CCV.Ball

variable {L n : Nat} {V : Type} [Space V]

def project (x : Box L V) : V := (layout L V).project x

theorem project_ip (t : V) (x : Box L V) :
    ip t (project x) = ordinaryProj (L+1) (fun k => ip t (read k x)) +
      (1/4 : Rat)^L * ip t x.extra := (layout L V).project_test t x

theorem proj_congr {m : Nat} {f g : Nat → Rat} (h : ∀ i, i < m → f i = g i) :
    ordinaryProj m f = ordinaryProj m g := by
  induction m with
  | zero => rfl
  | succ m ih => rw [ordinaryProj, ordinaryProj, ih (fun i hi => h i (by omega)), h m (by omega)]

theorem proj_zero {m : Nat} {f : Nat → Rat} (h : ∀ i, i < m → f i = 0) :
    ordinaryProj m f = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [ordinaryProj, ih (fun i hi => h i (by omega)), h m (by omega), Rat.mul_zero, Rat.zero_add]

theorem weight_cancel (L : Nat) : (1/4 : Rat)^L * (4 : Rat)^L = 1 := by
  rw [← Lean.Grind.CommSemiring.mul_pow, show (1/4 : Rat) * 4 = 1 by decide +kernel,
    Lean.Grind.Semiring.one_pow]

/-- The unique extra component solving the projection equation. `y` is the
    target projected vector, not a Taylor approximation to the endpoint. -/
def complete (L : Nat) (f : Nat → V) (y : V) : Box L V :=
  let x : Box L V := ⟨fun i => f i.val, y⟩
  ⟨x.cells, smulV (4^L) (subV y ((layout L V).prefix x (L+1)))⟩

theorem read_complete {k : Nat} (hk : k ≤ L) (f : Nat → V) (y : V) :
    read k (complete L f y) = f k := by rw [read_eq hk]; rfl

variable (R : Rep n V)

theorem ip_prefix (t : V) (x : Box L V) (m : Nat) :
    ip t ((layout L V).prefix x m) = ordinaryProj m (fun k => ip t (read k x)) := by
  induction m with
  | zero => rw [Layout.prefix, ip_smul_right, Rat.zero_mul]; rfl
  | succ m ih => rw [Layout.prefix, ip_add_right, ih, ip_smul_right]; rfl

include R

theorem project_complete (L : Nat) (f : Nat → V) (y : V) : project (complete L f y) = y := by
  let x : Box L V := ⟨fun i => f i.val, y⟩
  apply R.ext; intro t
  have e : ordinaryProj (L+1) (fun k => ip t (read k (complete L f y))) =
      ordinaryProj (L+1) (fun k => ip t (read k x)) := by
    apply proj_congr; intro i hi
    rw [read_complete (Nat.le_of_lt_succ hi), read_eq (Nat.le_of_lt_succ hi)]
  rw [project_ip, e]
  change _ + _ * ip t (smulV (4^L) (subV y ((layout L V).prefix x (L+1)))) = _
  rw [ip_smul_right, ← Rat.mul_assoc, weight_cancel, Rat.one_mul, ip_sub_right, ip_prefix]
  grind

theorem ext_project {u v : Box L V} (h : ∀ k, k ≤ L → read k u = read k v)
    (hp : project u = project v) : u = v := by
  apply ext h; apply R.ext; intro t
  have e := congrArg (ip t) hp
  rw [project_ip, project_ip, proj_congr (g := fun k => ip t (read k v))
    (fun i hi => by rw [h i (Nat.le_of_lt_succ hi)])] at e
  have w := Rat.add_left_cancel _ e
  have f := congrArg (fun r => (4 : Rat)^L * r) w
  simpa only [← Rat.mul_assoc, Rat.mul_comm ((4 : Rat)^L) ((1/4 : Rat)^L),
    weight_cancel, Rat.one_mul] using f

theorem project_star (L : Nat) (z : V) :
    project (star (L := L) z) = smulV ((1/4 : Rat)^L) z := by
  apply R.ext; intro t
  rw [project_ip, proj_zero (by
    intro i hi
    rw [read_star (Nat.le_of_lt_succ hi), ip_smul_right, Rat.zero_mul]),
    Rat.zero_add, ip_smul_right]
  rfl

#print axioms project_complete
#print axioms ext_project

end CCV.Spin.Box
