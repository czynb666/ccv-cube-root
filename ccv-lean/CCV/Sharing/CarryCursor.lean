import CCV.Sharing.Cursor
import CCV.Sharing.Arith

namespace CCV.Sharing.Cursor
open Words Replay

inductive Mode where
  | plus | minus | test

inductive PC where
  | sum | parity | carry | pass | cin
  | gen (h a : Nat) | prop (h a : Nat) | mix (h a : Nat)
  | lhs (i : Nat) | rhs (i : Nat) | raw (i : Nat)

def left (m : Mode) (w i : Nat) := match m with
  | .test => w+i
  | _ => i

def right (m : Mode) (w i : Nat) := match m with
  | .test => i
  | _ => w+i

def neg : Mode → Bool
  | .plus => false
  | .minus | .test => true

private def tap (a : Nat) : View PC := .leaf (.bin .and a a)

/-- One transition, using a fixed number of counters. No symbolic carry tree. -/
def step (m : Mode) (H w n : Nat) (src : Bus) : PC → View PC
  | .sum => .fork .xor .parity .carry
  | .parity => .fork .xor (.lhs n) (.rhs n)
  | .carry => .fork .or (.gen H 0) .pass
  | .pass => .fork .and (.prop H 0) .cin
  | .cin => .leaf (.lit (neg m))
  | .gen 0 a => if a < n then .fork .and (.lhs a) (.rhs a) else .leaf (.lit false)
  | .prop 0 a => if a < n then .fork .xor (.lhs a) (.rhs a) else .leaf (.lit true)
  | .gen (h+1) a => .fork .or (.gen h (a+2^h)) (.mix h a)
  | .prop (h+1) a => .fork .and (.prop h (a+2^h)) (.prop h a)
  | .mix h a => .fork .and (.prop h (a+2^h)) (.gen h a)
  | .lhs i => tap (src (left m w i))
  | .rhs i => if neg m then .fork .nand (.raw i) (.raw i) else tap (src (right m w i))
  | .raw i => tap (src (right m w i))

def argL (m : Mode) (w : Nat) : Word := fun i => .var (left m w i)
def argR (m : Mode) (w : Nat) : Word := fun i =>
  if neg m then .not (.var (right m w i)) else .var (right m w i)

def denote (m : Mode) (H w n : Nat) : PC → Expr
  | .sum => addC H (argL m w) (argR m w) (.lit (neg m)) n
  | .parity => .xor (argL m w n) (argR m w n)
  | .carry => carry H n (argL m w) (argR m w) (.lit (neg m))
  | .pass => .and (CarryMap.tree (argL m w) (argR m w) n H 0).p (.lit (neg m))
  | .cin => .lit (neg m)
  | .gen h a => (CarryMap.tree (argL m w) (argR m w) n h a).g
  | .prop h a => (CarryMap.tree (argL m w) (argR m w) n h a).p
  | .mix h a => .and (CarryMap.tree (argL m w) (argR m w) n h (a+2^h)).p
      (CarryMap.tree (argL m w) (argR m w) n h a).g
  | .lhs i => argL m w i
  | .rhs i => argR m w i
  | .raw i => .var (right m w i)

theorem step_sim (m : Mode) (H w n : Nat) (src : Bus) (u : PC) :
    view src (denote m H w n u) = (step m H w n src u).map (denote m H w n) := by
  cases u with
  | gen h a | prop h a =>
    cases h with
    | zero => by_cases h : a < n <;> simp only [denote, step, CarryMap.tree, h, ite_true,
        ite_false, CarryMap.neutral, CarryMap.bit, view, View.map]
    | succ => rfl
  | rhs => cases m <;> rfl
  | _ => rfl

/-- `mix` refers to a whole pair of `2^h` intervals. -/
def Fits (H n : Nat) : PC → Prop
  | .gen h a | .prop h a => h ≤ H ∧ a+2^h ≤ 2^H
  | .mix h a => h+1 ≤ H ∧ a+2^(h+1) ≤ 2^H
  | .lhs i | .rhs i | .raw i => i ≤ n
  | _ => True

theorem step_fits (m : Mode) (H w n : Nat) (src : Bus) (u : PC) (h : Fits H n u) :
    (step m H w n src u).Both (Fits H n) := by
  cases u with
  | gen k a | prop k a =>
    cases k with
    | zero => simp only [step]; split <;> simp only [View.Both, Fits] <;> omega
    | succ k =>
      simp only [step, View.Both, Fits, Nat.pow_succ] at *
      omega
  | mix k a =>
    simp only [step, View.Both, Fits, Nat.pow_succ] at *
    omega
  | rhs i => cases m <;> simp [step, neg, tap, View.Both, Fits] at * <;> omega
  | _ => simp [step, tap, View.Both, Fits]

def height (m : Mode) (H : Nat) := match m with
  | .minus => 2*H+5
  | _ => 2*H+4

def start : Mode → PC
  | .test => .carry
  | _ => .sum

def cell (m : Mode) (H w n : Nat) (x y : Bus) (b j : Nat) : Gate :=
  walk (step m H w n (arithSrc w x y 0)) (height m H) (start m) b j

theorem cell_correct (m : Mode) (H w n : Nat) (x y : Bus) (b j : Nat) :
    cell m H w n x y b j =
      slot (arithSrc w x y 0) (height m H) (denote m H w n (start m)) b j :=
  walk_correct _ _ (step_sim m H w n _) _ _ _ _

theorem cell_bounds {m : Mode} {H w n b j k a c r : Nat} {x y : Bus} {u : PC}
    (hj : j < slots (height m H)) (hb : b+slots (height m H) ≤ a)
    (hv : Visits (step m H w n (arithSrc w x y 0)) (height m H) (start m) b j k u c r) :
    k ≤ height m H ∧ Fits H n u ∧ c < a ∧ c+r = b+j ∧ r < slots k ∧ c+slots k ≤ a := by
  have init : Fits H n (start m) := by cases m <;> trivial
  obtain ⟨h1,h2,_,h3,h4,h5⟩ := hv.bounds hj _ init (step_fits m H w n _)
  exact ⟨h1,h2,by omega,h5,h4,by omega⟩

def rowGate (m : Mode) (H w : Nat) (x y : Bus) (b j : Nat) : Gate :=
  let s := slots (height m H)
  cell m H w (j/s) x y (b+j/s*s) (j%s)

theorem add_gate (H w : Nat) (x y : Bus) (b j : Nat) :
    (addB H w x y b).gate j = rowGate .plus H w x y b j := by
  rw [rowGate, cell_correct]; rfl

theorem sub_gate (H w : Nat) (x y : Bus) (b j : Nat) :
    (subB H w x y b).gate j = rowGate .minus H w x y b j := by
  rw [rowGate, cell_correct]; rfl

theorem ule_gate (H w : Nat) (x y : Bus) (b j : Nat) :
    (uleB H w x y b).gate j = cell .test H w w x y b j := by
  rw [cell_correct]; rfl

#print axioms step_sim
#print axioms cell_bounds
#print axioms add_gate
#print axioms sub_gate
#print axioms ule_gate

end CCV.Sharing.Cursor
