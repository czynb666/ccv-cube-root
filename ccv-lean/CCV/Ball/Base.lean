import Init

namespace CCV.Ball

/-- Only the pairing laws needed for quadratic tests; no choice of basis. -/
class Space (V : Type) where
  addV : V → V → V
  subV : V → V → V
  smulV : Rat → V → V
  ip : V → V → Rat
  ip_symm (x y : V) : ip x y = ip y x
  ip_add_left (x y z : V) : ip (addV x y) z = ip x z + ip y z
  ip_sub_left (x y z : V) : ip (subV x y) z = ip x z - ip y z
  ip_smul_left (a : Rat) (x y : V) : ip (smulV a x) y = a * ip x y
  ip_nonneg (x : V) : 0 ≤ ip x x

export Space (addV subV smulV ip ip_symm ip_add_left ip_sub_left ip_smul_left ip_nonneg)

variable {V : Type} [Space V]

theorem ip_add_right (x y z : V) : ip x (addV y z) = ip x y + ip x z := by
  rw [ip_symm x, ip_add_left, ip_symm y, ip_symm z]

theorem ip_sub_right (x y z : V) : ip x (subV y z) = ip x y - ip x z := by
  rw [ip_symm x, ip_sub_left, ip_symm y, ip_symm z]

theorem ip_smul_right (a : Rat) (x y : V) : ip x (smulV a y) = a * ip x y := by
  rw [ip_symm x, ip_smul_left, ip_symm y]

def N (u : V) : Rat := ip u u
def q (X : V → V) (u : V) : Rat := ip u (X u)
def SA (X : V → V) : Prop := ∀ u v, ip u (X v) = ip (X u) v
def PSD (X : V → V) : Prop := ∀ u, 0 ≤ q X u
def InvPair {W : Type} (X Y : W → W) : Prop := (∀ u, X (Y u) = u) ∧ (∀ u, Y (X u) = u)

def a (l : Rat) : Rat := (1/l + l)/2
def b (l : Rat) : Rat := (1/l - l)/2
def B (l : Rat) (X T : V → V) (u v : V) : Rat :=
  (1/l)/2 * q X (addV u v) - l/2 * q X (subV u v) - 2 * ip v (T u)
def InBall (l : Rat) (X T : V → V) : Prop := ∀ u v, 0 ≤ B l X T u v
def Sandwich (l : Rat) (X Y : V → V) : Prop :=
  ∀ u, l * q X u ≤ q Y u ∧ q Y u ≤ 1/l * q X u

def Lower (c : Rat) (X : V → V) : Prop := ∀ u, c * N u ≤ q X u
def Upper (c : Rat) (X : V → V) : Prop := ∀ u, q X u ≤ c * N u
def Err (e : Rat) (E : V → V) : Prop := Lower (-e) E ∧ Upper e E
def Near (e : Rat) (X Y : V → V) : Prop :=
  ∀ u, -e * N u ≤ q X u - q Y u ∧ q X u - q Y u ≤ e * N u

theorem N_nonneg (u : V) : 0 ≤ N u := ip_nonneg u

end CCV.Ball
