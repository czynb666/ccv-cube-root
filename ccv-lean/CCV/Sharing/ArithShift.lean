import CCV.Sharing.Arith
import CCV.Sharing.Stages

namespace CCV.Sharing
open Words

inductive ShiftDir where
  | left
  | right

def shiftOp (dir : ShiftDir) (w : Nat) : Nat → Word → Word :=
  match dir with
  | .left => Wire.push
  | .right => Wire.drop w

/-- High control bits need no large power in the address computation. -/
def shiftAmount (w j : Nat) := if j < w.log2 + 1 then min w (2^j) else w

theorem shiftAmount_eq (w j : Nat) : shiftAmount w j = min w (2^j) := by
  unfold shiftAmount
  split
  · rfl
  next h =>
    have hl : w < 2^(w.log2+1) := Nat.lt_log2_self
    exact (Nat.min_eq_left (Nat.le_trans (Nat.le_of_lt hl)
      (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt h)))).symm

theorem shiftOp_eq (dir : ShiftDir) (w j : Nat) (x : Word) {i : Nat} (hi : i < w) :
    shiftOp dir w (shiftAmount w j) x i = shiftOp dir w (2^j) x i := by
  rw [shiftAmount_eq]
  by_cases h : 2^j ≤ w
  · rw [Nat.min_eq_right h]
  rw [Nat.min_eq_left (by omega : w ≤ 2^j)]
  cases dir with
  | left => simp [shiftOp, Wire.push, Nat.not_le.mpr hi, show ¬ 2^j ≤ i by omega]
  | right => simp [shiftOp, Wire.drop, Wire.low, show ¬ w+i < w by omega,
      show ¬ 2^j+i < w by omega]

/-- The shifted arm is wiring inside one mux template, not a second circuit. -/
def barrelStepB (dir : ShiftDir) (w j : Nat) (x : Bus) (a : Nat) : Build Bus :=
  patches w 3 (Wire.choose (.var (w+w)) (shiftOp dir w (shiftAmount w j) Expr.var) Expr.var)
    (arithSrc w x x a)

variable {v : Trace} {ρ : Env} {b d w k ac : Nat} {ax ay : Bus} {x y : Word} {c : Expr}

theorem barrelStepB_spec (dir : ShiftDir) (j : Nat) (hx : Rep v ρ b d w ax x)
    (hc : Bit v ρ b d ac c) : Spec v b (barrelStepB dir w j ax ac) (chooseN w)
      (fun a => Rep v ρ (b+chooseN w) (d+chooseD) w a
        (Wire.choose c (shiftOp dir w (2^j) x) x)) := by
  have l := (arithModels ac hx hx).1
  have hs : WModels v ρ b d w (arithSrc w ax ax ac)
      (shiftOp dir w (shiftAmount w j) Expr.var) (shiftOp dir w (2^j) x) := by
    intro i hi
    rw [shiftOp_eq dir w j _ hi]
    cases dir with
    | left => exact l.push (2^j) i hi
    | right => exact l.drop (2^j) i hi
  have hd : Shallow w (shiftOp dir w (shiftAmount w j) Expr.var) 0 := by
    cases dir with
    | left => exact Wire.push_depth _ (lhsShallow w)
    | right => exact Wire.drop_depth _ (lhsShallow w)
  exact (hs.choose (arithCtrl w ax ax hc) l).emit
    (Wire.choose_depth (c := .var (w+w)) (Nat.le_refl 0) hd (lhsShallow w))

def barrelN (w k : Nat) := k * chooseN w
def barrelD (k : Nat) := k * chooseD

def barrelAt (w b : Nat) (x : Bus) : Nat → Bus
  | 0 => x
  | j+1 => fun i => root (b+j*chooseN w+i*slots 3) 3

/-- Address the preceding row directly even when the number of stages is large. -/
def barrelB (dir : ShiftDir) (w : Nat) (x y : Bus) (k : Nat) : Build Bus := fun b =>
  let rows := parB k (chooseN w) (fun j => barrelStepB dir w j (barrelAt w b x j) (y j)) b
  ⟨rows.size, rows.gate, barrelAt w b x k⟩

theorem barrelB_size (dir : ShiftDir) (w : Nat) (x y : Bus) (k b : Nat) :
    (barrelB dir w x y k b).size = barrelN w k := rfl

theorem barrelB_addr (dir : ShiftDir) (w : Nat) (x y : Bus) (k b i : Nat) :
    (barrelB dir w x y k b).out i = barrelAt w b x k i := rfl

theorem barrelB_spec (dir : ShiftDir) (hx : Rep v ρ b d w ax x) (hy : Rep v ρ b d k ay y) :
    Spec v b (barrelB dir w ax ay k) (barrelN w k)
      (fun a => Rep v ρ (b+barrelN w k) (d+barrelD k) w a (Wire.barrel (shiftOp dir w) x y k)) := by
  let I := fun j => Rep v ρ (b+j*chooseN w) (d+j*chooseD) w (barrelAt w b ax j)
    (Wire.barrel (shiftOp dir w) x y j)
  change Spec v b (parB k (chooseN w) (fun j => barrelStepB dir w j (barrelAt w b ax j) (ay j)))
    (k*chooseN w) (fun _ => I k)
  apply Spec.stages I
  · simpa only [I, Nat.zero_mul, Nat.add_zero, barrelAt, Wire.barrel] using hx
  intro j hj ih
  have hc := (hy j hj).mono (Nat.le_add_right b (j*chooseN w)) (Nat.le_add_right d (j*chooseD))
  intro e
  obtain ⟨hn,hs,hr⟩ := barrelStepB_spec dir j ih hc e
  refine ⟨hn,hs,?_⟩
  unfold I
  rw [Nat.succ_mul, Nat.succ_mul, ← Nat.add_assoc, ← Nat.add_assoc d, Wire.barrel]
  exact hr

#print axioms shiftAmount_eq
#print axioms barrelStepB_spec
#print axioms barrelB_spec

end CCV.Sharing
