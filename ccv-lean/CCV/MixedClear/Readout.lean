import CCV.MixedClear.Compile

namespace CCV.MixedClear
open Sharing MixedSeries
open Series (Seq mv rs_congr)

def decoded (C : Replay.Dag) (xs : List Bool) (m n b : Nat) (a : Bus × MixedDag.Lines) : Seq :=
  fun i => (signedAt C xs (width n b) (a.2 i) : Rat) /
    power (busValue C xs (width n b) a.1) (weight m i)

private def rhs (n : Nat) (F : System Rat) (x : Seq) (i : Nat) :=
  F.u i + mv n F.A x i + bil n F x x i

variable {m n i : Nat} {F : System Rat}

private theorem rhs_eq (ho : Ordered m n F) (hi : i < n) {x y : Seq}
    (he : ∀ j, j < i → x j = y j) : rhs n F x i = rhs n F y i := by
  have hl : mv n F.A x i = mv n F.A y i := by
    apply rs_congr
    intro j hj
    by_cases h : F.A i j = 0
    · rw [h,Rat.zero_mul,Rat.zero_mul]
    · rw [he j (ho.linear i hi j hj h)]
  unfold rhs
  rw [hl]
  apply congrArg (F.u i + mv n F.A y i + ·)
  apply rs_congr
  intro j hj
  apply rs_congr
  intro k hk
  by_cases h : F.Q i j k = 0
  · rw [h,Rat.zero_mul,Rat.zero_mul]
  · have hs := ho.quad i hi j hj k hk h
    have hj' : 0 < level m j := Nat.succ_pos _
    have hk' : 0 < level m k := Nat.succ_pos _
    rw [he j (level_lt (m := m) (by omega)),he k (level_lt (m := m) (by omega))]

/-- Sequential witness of existence only. Neither the graph nor its input tape
    calls this recurrence. -/
private def forward (n : Nat) (F : System Rat) (i : Nat) : Rat :=
  rhs n F (fun j => if _h : j < i then forward n F j else 0) i
termination_by i

private theorem forward_solution (ho : Ordered m n F) : Solution n F (forward n F) := by
  intro i hi
  change forward n F i = rhs n F (forward n F) i
  rw [forward]
  exact rhs_eq ho hi (fun j hj => dite_eq_left hj)

/-- The two observed words determine a rational solution without a supplied
    solution, bounds on its size, or a rational evaluation primitive. -/
theorem Answer.solution {C : Replay.Dag} {xs : List Bool} {d b : Nat} {a : Bus × MixedDag.Lines}
    {R : System Fraction} (ha : Answer C xs d m n b a R) (hr : Presents n R F)
    (ho : Ordered m n F) : Solution n F (decoded C xs m n b a) := by
  have hx := forward_solution ho
  have he : ∀ i, i < n → decoded C xs m n b a i = forward n F i := fun _ hi => ha.decode hr ho hx hi
  intro i hi
  exact (he i hi).trans ((hx i hi).trans (rhs_eq ho hi fun j hj => (he j (Nat.lt_trans hj hi)).symm))

#print axioms Answer.solution

end CCV.MixedClear
