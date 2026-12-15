import CCV.MixedSchedule.Outputs
import CCV.Sharing.ArithSigned
import CCV.Sharing.Signed

namespace CCV.MixedOut

open MixedSchedule Sharing

variable {P n k : Nat}

/-- Arithmetic syntax has no data-valued literals. Only dimensions, small
    constants and the fixed grid can appear in the code. -/
inductive Term (n : Nat) : Nat → Type where
  | input (i : Fin n) : Term n 0
  | num (c : Nat) (hc : c ≤ n + 9 := by omega) : Term n 0
  | grid : Term n 0
  | lift {k : Nat} (x : Term n k) : Term n (k+1)
  | plus {k : Nat} (x y : Term n k) (h : k < 8 := by decide) : Term n (k+1)
  | minus {k : Nat} (x y : Term n k) (h : k < 8 := by decide) : Term n (k+1)
  | times {k : Nat} (x y : Term n k) (h : k < 8 := by decide) : Term n (k+1)
  | sum {k : Nat} (x : Fin n → Term n k) (h : k < 8 := by decide) : Term n (k+1)

def Term.val (u : Cell P n) : {k : Nat} → Term n k → Int
  | _, .input i => (u i).toInt
  | _, .num c _ => c
  | _, .grid => Series.radix (bits P n)
  | _, .lift x => x.val u
  | _, .plus x y _ => x.val u + y.val u
  | _, .minus x y _ => x.val u - y.val u
  | _, .times x y _ => x.val u * y.val u
  | _, .sum x _ => Readout.total fun i => (x i).val u

def Term.bus (P : Nat) (addr : Readout.Address n) : {k : Nat} → Term n k → Readout.Bus P n k
  | _, .input i => .input P n (addr i)
  | _, .num c hc => .num P n c hc
  | _, .grid => .gridWord P n
  | k+1, .lift x => (x.bus P addr).extend (k+1) (Nat.le_succ k)
  | _, .plus x y h => (x.bus P addr).plus (y.bus P addr) h
  | _, .minus x y h => (x.bus P addr).minus (y.bus P addr) h
  | _, .times x y h => (x.bus P addr).times (y.bus P addr) h
  | _, .sum x h => .sum (fun i => (x i).bus P addr) h

def stepN (P n k : Nat) :=
  let H := Readout.height P n
  let w := Readout.work P n k
  let u := Readout.work P n (k+1)
  addN H u + subN H u + sMulWordN H w + sumWideN H (Series.rounds n) w

def wordN (P n : Nat) : Nat → Nat
  | 0 => Readout.work P n 0
  | k+1 => (n+2) * wordN P n k + stepN P n k

def layerD (P n : Nat) :=
  let H := Readout.height P n
  addD H + subD H + timesD H + sumWideD H (Series.rounds n)

def wordD (P n k : Nat) := k * layerD P n
def cmpN (P n : Nat) := wordN P n 7 + (wordN P n 7 + sleN (Readout.height P n) (Readout.work P n 7))
def cmpD (P n : Nat) := wordD P n 7 + sleD (Readout.height P n)
def checksN (P n : Nat) := (cmpN P n + (cmpN P n + slots 1)) + (n * cmpN P n + n * cmpN P n)
def checksD (P n : Nat) := cmpD P n + 2
def rowH (n : Nat) := 2 * Series.rounds n + 8
def rowN (n : Nat) := (n+7) * slots (rowH n)
def rowD (n : Nat) := rowH n + 1
def totalN (P n : Nat) := Route.total P n + 2*P * (checksN P n + rowN n)
def totalD (P n : Nat) := if P = 0 then 0 else Route.height P + 1 + (checksD P n + rowD n)

abbrev Compiler := (P : Nat) → {n k : Nat} → Readout.Address n → Term n k → Build Bus

def Sources (v : Trace) (z d P : Nat) (addr : Readout.Address n) :=
  ∀ i : Fin n, Rep v v.val z d (width P n) (addr i) (fun j => .var (addr i j))

def CompileLaw (emit : Compiler) : Prop := ∀ {P n k v z d} {addr : Readout.Address n},
  Sources v z d P addr → ∀ x : Term n k,
  Spec v z (emit P addr x) (wordN P n k) fun r =>
    Rep v v.val (z+wordN P n k) (d+wordD P n k) (Readout.work P n k) r (x.bus P addr).raw

def RowWires (v : Trace) (ρ : Env) (z d : Nat) (u : Cell P n) (addr : Readout.Address n) :=
  ∀ i : Fin n, Rep v ρ z d (width P n) (addr i) (fun j => .lit ((u i).getLsbD j))

def cmpB (emit : Compiler) (P : Nat) (addr : Readout.Address n) (x y : Term n 7) : Build Nat :=
  seqB (emit P addr x) fun a => seqB (emit P addr y) fun b =>
  sleB (Readout.height P n) (Readout.work P n 7) a b

def CompareLaw (emit : Compiler) : Prop := ∀ {P n v ρ z d} {u : Cell P n} {addr : Readout.Address n},
  RowWires v ρ z d u addr → ∀ x y : Term n 7,
  Spec v z (cmpB emit P addr x y) (cmpN P n) fun r =>
    Bit v ρ (z+cmpN P n) (d+cmpD P n) r (.lit (decide (x.val u ≤ y.val u)))

structure TestWires (v : Trace) (ρ : Env) (z d : Nat) (t : Readout.Tests n Bool)
    (r : Readout.Tests n Nat) : Prop where
  bit : Bit v ρ z d r.bit (.lit t.bit)
  p : ∀ i, Bit v ρ z d (r.p i) (.lit (t.p i))
  q : ∀ i, Bit v ρ z d (r.q i) (.lit (t.q i))

structure Ports (n : Nat) where
  kind : Option Model.Kind → Nat
  value : Option (Model.Val n) → Nat

structure PortWires (v : Trace) (ρ : Env) (z d : Nat) (u : Option (Model.Val n))
    (r : Ports n) : Prop where
  kind : ∀ k, Bit v ρ z d (r.kind k) (.lit (decide (u.map Model.Val.kind = k)))
  value : ∀ w, Bit v ρ z d (r.value w) (.lit (decide (u = w)))

def kindOf (s t : Bool) : Option Model.Kind :=
  if s then some .bit else if t then some .plane else none

end CCV.MixedOut
