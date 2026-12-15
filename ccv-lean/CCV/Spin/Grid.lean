import CCV.Spin.PlaneReadout
import CCV.Words.Rounding

namespace CCV.Spin.Grid

variable {m g : Nat}

/-- Signed nearest numerator on the 1/g grid; the integer routine rounds ties outwards. -/
def code (g : Nat) (x : Rat) : Int :=
  Words.roundGrid x.num x.den g ((x.num * (g : Int)).natAbs / x.den)

def decode (g : Nat) (a : Int) : Rat := a / (g : Rat)

theorem half (hg : 0 < g) (x : Rat) :
    -(1 / (g : Rat))/2 ≤ decode g (code g x) - x ∧
    decode g (code g x) - x ≤ (1 / (g : Rat))/2 := by
  have he : 2 * (x.num * (g : Int) - code g x * (x.den : Int)).natAbs ≤ x.den :=
    Words.roundGrid_half x.den_pos rfl
  have hi : x.num * (g : Int) + x.num * (g : Int) ≤
      (x.den : Int) + code g x * (x.den : Int) + code g x * (x.den : Int) := by omega
  have lo : code g x * (x.den : Int) + code g x * (x.den : Int) ≤
      (x.den : Int) + x.num * (g : Int) + x.num * (g : Int) := by omega
  have hu := Rat.intCast_le_intCast.mpr hi
  have hl := Rat.intCast_le_intCast.mpr lo
  simp only [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_natCast] at hu hl
  have hb := Rat.natCast_pos.mpr x.den_pos
  have hp := Rat.natCast_pos.mpr hg
  have hx : x * (x.den : Rat) = (x.num : Rat) := by
    have e := Rat.num_divInt_den x
    rw [Rat.divInt_eq_div, Rat.intCast_natCast] at e
    exact (congrArg (· * (x.den : Rat)) e.symm).trans (Rat.div_mul_cancel (Rat.ne_of_gt hb))
  have hk : decode g (code g x) * (g : Rat) = (code g x : Rat) := Rat.div_mul_cancel (Rat.ne_of_gt hp)
  have ht : 1 / (g : Rat) * g = 1 := Rat.div_mul_cancel (Rat.ne_of_gt hp)
  rw [← hx, ← hk] at hu hl
  have ht' := congrArg (· * (x.den : Rat)) ht
  constructor <;> apply Rat.le_of_mul_le_mul_right _ (Rat.mul_pos hp hb) <;> grind

/-- Complete only the omitted coordinate. The stored data consist of the scalar
    and the first m vector coordinates, not the exponentially large action. -/
def restore (a : Rat) (z : Z m) : Mat (m+1) :=
  let v : Z (m+1) := fun i => if h : i.val < m then z ⟨i.val, h⟩ else 0
  ⟨a, fun i => v i - Four.spike (Fin.last m) (Four.sum v) i⟩

theorem centered (a : Rat) (z : Z m) : Centered (restore a z) := by
  simp only [Centered, restore, Four.sum_sub, Four.sum_spike, Rat.sub_self]

theorem coord (a : Rat) (z : Z m) (i : Fin (m+1)) (hi : i.val < m) :
    (restore a z).z i = z ⟨i.val, hi⟩ := by
  have he : i ≠ Fin.last m := by intro e; subst i; simp at hi
  simp only [restore, dite_eq_left hi, Four.spike, ite_eq_right he]
  grind

theorem restore_exact {A : Mat (m+1)} (h : Centered A) :
    restore A.a (fun i : Fin m => A.z i.castSucc) = A := by
  apply Centered.ext_except (Fin.last m) (centered _ _) h rfl
  intro i hi
  have hi' : i.val < m := by
    have : i.val ≠ m := fun e => hi (Fin.ext e)
    omega
  exact coord _ _ i hi'

def store (g : Nat) (A : Mat (m+1)) : Int × (Fin m → Int) :=
  (code g A.a, fun i => code g (A.z i.castSucc))

def load (g : Nat) (v : Int × (Fin m → Int)) : Mat (m+1) :=
  restore (decode g v.1) (fun i => decode g (v.2 i))

def rounded (g : Nat) (A : Mat (m+1)) : Mat (m+1) := load g (store g A)

theorem rounded_centered (g : Nat) (A : Mat (m+1)) : Centered (rounded g A) := centered ..

theorem rounded_coord (g : Nat) (A : Mat (m+1)) (i : Fin (m+1)) (hi : i.val < m) :
    (rounded g A).z i = decode g (code g (A.z i)) := by
  rw [rounded, load, coord _ _ i hi]; rfl

#print axioms half
#print axioms restore_exact
#print axioms rounded_centered
#print axioms rounded_coord

end CCV.Spin.Grid
