import CCV.MixedTensor.Address

namespace CCV.MixedTensor

open CCV.Spin CCV.Spin.Coordinates CCV.Slots CCV.Slots.Mix CCV.MixedSeries
open CCV.Series (Seq rs)

variable {k L P i t c : Nat} {hn : 3 ≤ k+1} {r : Rat}
    {nodes : List (Node (k+1))} {y : Nat → Data k}

/-- All three coefficients for one scalar output address. -/
structure Slice where
  u : Rat := 0
  A : Seq := fun _ => 0
  Q : Nat → Seq := fun _ _ => 0

def parent (P t a : Nat) (f : Mat (k+1) → Rat) : Seq :=
  block (k+1) (start P k t a) (fun d => f (basis k d))

/-- At order t+1 take parent order t-d and own order d+1, for d < t. -/
def convolution (P t a i : Nat) (f : Mat (k+1) → Mat (k+1) → Rat) : Nat → Seq :=
  pairs (k+1) t (fun d => start P k (t-d-1) a) (fun d => start P k d i)
    (fun b e => f (basis k b) (basis k e))

/-- In particular the inverse row uses the exact inverse of the old parent,
    and the two binary contributions are added even at coincident addresses. -/
def coefficients (hn : 3 ≤ k+1) (r : Rat) (y : Nat → Data k) (P t i c : Nat) :
    Option (Node (k+1)) → Slice
  | none => {}
  | some (.src .high) => { u := coord (k := k) (scalar (if t = 0 then r else 0)) c }
  | some (.src .low) => { u := coord (k := k) (scalar (r⁻¹ * (-1)^(t+1))) c }
  | some (.un (.lin o) a) => { A := parent P t a fun H => coord (un hn o H H) c }
  | some (.bin o a b) =>
    { A := fun j => parent P t a (fun H => coord (bin hn o H (scalar 0)) c) j +
        parent P t b (fun V => coord (bin hn o (scalar 0) V) c) j }
  | some (.un .inv a) =>
    let p := decode (y a)
    { A := parent P t a fun H => coord (kernel p H (inv p)) c
      Q := convolution P t a i fun H V => coord (kernel p H V) c }

def system (hn : 3 ≤ k+1) (r : Rat) (nodes : List (Node (k+1))) (y : Nat → Data k)
    (P : Nat) : System Rat :=
  let s := onFlat P k fun t i c => coefficients hn r y P t i c nodes[i]?
  { u := fun p => (s p).u, A := fun p => (s p).A, Q := fun p => (s p).Q }

def slice (F : System Rat) (p : Nat) : Slice := ⟨F.u p, F.A p, F.Q p⟩

theorem system_at (hi : i < P) (hc : c < k+1) :
    slice (system hn r nodes y P) (start P k t i + c) = coefficients hn r y P t i c nodes[i]? := by
  simp only [slice, system, onFlat_at _ hi hc]

/-- Values of the old array outside the actual graph cannot affect any entry. -/
theorem system_congr {y' : Nat → Data k} (htop : Lift.Topo nodes)
    (hy : ∀ j, j < nodes.length → y j = y' j) :
    system hn r nodes y P = system hn r nodes y' P := by
  have hs : (fun t i c => coefficients hn r y P t i c nodes[i]?) =
      (fun t i c => coefficients hn r y' P t i c nodes[i]?) := by
    funext t i c
    cases h : nodes[i]? with
    | none => rfl
    | some q =>
      cases q with
      | src o => cases o <;> rfl
      | bin => rfl
      | un o j =>
        have hj := Nat.lt_trans (htop i _ h j (by simp [Lift.Row.refs])) (List.getElem?_eq_some_iff.mp h).1
        cases o with
        | lin => rfl
        | inv => rw [coefficients, coefficients, hy j hj]
  unfold system
  rw [hs]

/-- The tables are an input only to the witness, never to `system`. -/
def flat (P count : Nat) (a : Nat → Table L k) : Seq :=
  onFlat P k fun t i c => if i < count then coord ((a i).coeff (t+1)) c else 0

theorem flat_at {count : Nat} (a : Nat → Table L k) (hi : i < count) (hp : count ≤ P)
    (hc : c < k+1) :
    flat P count a (start P k t i + c) = coord ((a i).coeff (t+1)) c := by
  rw [flat, onFlat_at _ (Nat.lt_of_lt_of_le hi hp) hc, ite_eq_left hi]

theorem flat_pad {count : Nat} (a : Nat → Table L k) (hi : count ≤ i) (h : i < P)
    (hc : c < k+1) : flat P count a (start P k t i + c) = 0 := by
  rw [flat, onFlat_at _ h hc, ite_eq_right (Nat.not_lt_of_le hi)]

theorem system_pad (hi : nodes.length ≤ i) (h : i < P) (hc : c < k+1) :
    slice (system hn r nodes y P) (start P k t i + c) = {} := by
  rw [system_at h hc, List.getElem?_eq_none hi, coefficients]

def Slice.eval (s : Slice) (n : Nat) (x : Seq) :=
  s.u + rs n (fun j => s.A j * x j) + rs n (fun j => rs n (fun l => s.Q j l * (x j * x l)))

theorem eval_eq (F : System Rat) (n : Nat) (x : Seq) (p : Nat) :
    (slice F p).eval n x = F.u p + Series.mv n F.A x p + bil n F x x p := rfl

private theorem sum_zero (n : Nat) : rs n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Series.rs_succ, ih, Rat.add_zero]

theorem eval_source (u : Rat) (n : Nat) (x : Seq) :
    Slice.eval { u := u } n x = u := by
  simp only [Slice.eval, Rat.zero_mul, sum_zero, Rat.add_zero]

theorem eval_linear (A : Seq) (n : Nat) (x : Seq) :
    Slice.eval { A := A } n x = rs n (fun j => A j * x j) := by
  simp only [Slice.eval, Rat.zero_mul, sum_zero, Rat.add_zero, Rat.zero_add]

#print axioms system_at
#print axioms system_congr
#print axioms system_pad
#print axioms flat_at
#print axioms flat_pad

end CCV.MixedTensor
