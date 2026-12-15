import CCV.Spin.Readout
import CCV.Spin.Grid

namespace CCV.Spin.Coordinates

open CCV.Lift CCV.Lift.Mixed CCV.Model

variable {k : Nat}

/-- For N = k+1, one scalar and k free coordinates. -/
abbrev Data (k : Nat) := Rat × Z k

def encode (A : Mat (k+1)) : Data k := (A.a, fun i => A.z i.castSucc)
def decode (v : Data k) := Grid.restore v.1 v.2

theorem recover {A : Mat (k+1)} (h : Centered A) : decode (encode A) = A := Grid.restore_exact h

theorem centered (u : Data k) : Centered (decode u) := Grid.centered ..

theorem encode_decode (u : Data k) : encode (decode u) = u := by
  refine Prod.ext rfl (funext fun i => ?_)
  exact Grid.coord u.1 u.2 i.castSucc i.isLt

theorem proj_centered (hn : 3 ≤ k+1) (u : Val (k+1)) : Centered ((model hn).proj u) := by
  rcases u with (_ | _) | (_ | i | _) <;> first | exact centered_scalar _ | exact centered_P _

theorem lc_centered (hn : 3 ≤ k+1) (f : Form (k+1)) : Centered ((model hn).lc f) := by
  have hn2 : 2 ≤ k+1 := by omega
  have h : Centered (Spin.Mixed.rawUnit f) := by
    cases f <;> first | exact centered_scalar _ | exact (centered_P _).add (centered_P _)
  unfold model
  rw [Spin.Mixed.lc_eq _ hn2]
  exact (centered_scalar _).sub (h.add (centered_scalar _)).inv

theorem src_centered (hn : 3 ≤ k+1) (r : Rat) (a : Source) :
    Centered ((alg (model hn) (scalar r)).src a) := by
  cases a
  · exact centered_scalar r
  · exact (centered_scalar r).inv

theorem un_centered (hn : 3 ≤ k+1) (r : Rat) (a : Unary (k+1)) (u : Data k) :
    Centered ((alg (model hn) (scalar r)).un a (decode u)) := by
  cases a with
  | inv => exact (centered u).inv
  | lin a =>
    cases a with
    | dual => exact (centered u).hat.scl _
    | perm f =>
      change Four.mass (Four.push f (decode u).z) = 0
      rw [Four.mass_push]; exact centered u
    | ellP => exact centered_scalar _
    | scaledQ => exact (centered_scalar _).scl _

theorem bin_centered (hn : 3 ≤ k+1) (r : Rat) (a : Binary (k+1)) (u v : Data k) :
    Centered ((alg (model hn) (scalar r)).bin a (decode u) (decode v)) := by
  cases a with
  | seed t =>
    have h := proj_centered hn t
    exact (h.scl _).add (((centered_scalar 1).sub h).scl _)
  | add => exact (centered u).add (centered v)
  | pack i j => exact ((centered_P i).scl _).add ((centered_P j).scl _)
  | addLc f => exact (centered u).add ((lc_centered hn f).scl _)

def arithmetic (hn : 3 ≤ k+1) (r : Rat) : Alg (lang (k+1)) (Data k) where
  src a := encode ((alg (model hn) (scalar r)).src a)
  un a u := encode ((alg (model hn) (scalar r)).un a (decode u))
  bin a u v := encode ((alg (model hn) (scalar r)).bin a (decode u) (decode v))

theorem eval_row (hn : 3 ≤ k+1) (r : Rat) (row : Row (lang (k+1))) (v : Nat → Option (Data k)) :
    (row.eval (arithmetic hn r) v).map decode =
      row.eval (alg (model hn) (scalar r)) (fun i => (v i).map decode) := by
  cases row with
  | src a => exact congrArg some (recover (src_centered hn r a))
  | un a i =>
    rw [Row.eval, Row.eval]
    cases v i with
    | none => rfl
    | some u => exact congrArg some (recover (un_centered hn r a u))
  | bin a i j =>
    rw [Row.eval, Row.eval]
    cases v i with
    | none => rfl
    | some u =>
      cases v j with
      | none => rfl
      | some w => exact congrArg some (recover (bin_centered hn r a u w))

theorem rows (hn : 3 ≤ k+1) (r : Rat) {rs : List (Row (lang (k+1)))} (ht : Topo rs) (i : Nat) :
    (read (arithmetic hn r) rs i).map decode = read (alg (model hn) (scalar r)) rs i := by
  by_cases hi : i < rs.length
  · apply read_unique _ ht (fun j => (read (arithmetic hn r) rs j).map decode) _ hi
    intro j row hj
    rw [read_eq _ ht hj, eval_row]
  · rw [read_outside _ (by omega : rs.length ≤ i), read_outside _ (by omega : rs.length ≤ i)]; rfl

def observe (hn : 3 ≤ k+1) (m : Nat) (x : Nat → Bool) (gs : List (Gate (k+1))) :=
  Lift.Mixed.observe (model hn) x gs
    (fun i => (read (arithmetic hn (radius m)) (net x gs).rows i).map decode)

theorem readout (hn : 3 ≤ k+1) {m : Nat} (hm : 0 < m) {x : Nat → Bool}
    {gs : List (Gate (k+1))} {s : Store (Val (k+1))} (h : run x gs = some s)
    (cap : gs.countP fee ≤ m^3) : observe hn m x gs = s.out := by
  have e : (fun i => (read (arithmetic hn (radius m)) (net x gs).rows i).map decode) =
      exactRows hn m x gs := funext (rows hn _ (wiring h).1)
  rw [observe, e]; exact exact_readout hn hm h cap

#print axioms encode_decode
#print axioms eval_row
#print axioms rows
#print axioms readout

end CCV.Spin.Coordinates
