import CCV.MixedKernel.Graph
import CCV.BooleanGraph

namespace CCV.MixedKernel
open CCV.Sharing CCV.MixedSeries CCV.MixedClear CCV.MixedCoefficients CCV.MixedCoefficients.Ports
open CCV.Replay (Dag)
open CCV.BooleanGraph (bounded bounded_depth pin pin_spec)
open CCV.Slots.Mix (Node)

variable {C : Dag} {xs : List Bool} {ρ : Env} {d B n k : Nat}

private def up (C : Dag) (d : Nat) (a : Bus) : Bus := fun i => pin C d (a i)
private def liftPort (C : Dag) (d : Nat) (p : Port) : Port := ⟨up C d p.num,up C d p.den⟩
private def liftMatrix (C : Dag) (d : Nat) (u : Matrix n) : Matrix n :=
  ⟨liftPort C d u.a,fun i => liftPort C d (u.z i)⟩
private def liftTable (C : Dag) (d : Nat) (o : Table k) : Table k :=
  ⟨liftPort C d o.zero, fun h => liftMatrix C d (o.A h), fun h w => liftMatrix C d (o.Q h w)⟩

private theorem lift_rep {a : Bus} {x : Words.Word}
    (h : Rep (dagTrace C xs) ρ C.size d n a x) :
    Rep (dagTrace (bounded C d) xs) ρ (bounded C d).size d n (up C d a) x := by
  intro i hi
  have b := h i hi
  have he := pin_spec C b.lt b.depth
  exact ⟨he.1,(he.2 xs).trans b.eval,bounded_depth C he.1⟩

private theorem lift_entry {a : Port} {q : Fraction}
    (h : Entry (dagTrace C xs) ρ C.size d B a q) :
    Entry (dagTrace (bounded C d) xs) ρ (bounded C d).size d B (liftPort C d a) q := by
  obtain ⟨_,hn,en⟩ := h.num
  obtain ⟨_,hd,ed⟩ := h.den
  exact ⟨⟨_,lift_rep hn,en⟩, ⟨_,lift_rep hd,ed⟩, h.pos⟩

private theorem lift_matrix {a : Matrix n} {X : FMat n}
    (h : MatrixAt (dagTrace C xs) ρ C.size d B a X) :
    MatrixAt (dagTrace (bounded C d) xs) ρ (bounded C d).size d B (liftMatrix C d a) X :=
  ⟨lift_entry h.a, fun i => lift_entry (h.z i)⟩

private theorem lift_table {o : Table k} {p : FMat (k+1)}
    (h : TableAt (dagTrace C xs) ρ C.size d B o p) :
    TableAt (dagTrace (bounded C d) xs) ρ (bounded C d).size d B (liftTable C d o) p :=
  ⟨lift_entry h.zero, fun i hi => lift_matrix (h.A i hi),
    fun i hi j hj => lift_matrix (h.Q i hi j hj)⟩

/-- Signed numerator and unsigned denominator read directly from a Boolean DAG. -/
def observe (C : Dag) (xs : List Bool) (B : Nat) (a : Port) : Fraction :=
  ⟨signedAt C xs (B+2) a.num, busValue C xs (B+2) a.den⟩

theorem read_entry {a : Port} {q : Fraction} (h : Entry (dagTrace C xs) ρ C.size d B a q) :
    DivBus C (B+2) d a.num ∧ DivBus C (B+2) d a.den ∧ observe C xs B a = q := by
  obtain ⟨_,hn,en⟩ := h.num
  obtain ⟨hd,ed⟩ := h.den.read (Nat.le_refl _)
  refine ⟨fun i hi => ⟨(hn i hi).lt,(hn i hi).depth⟩, hd, ?_⟩
  rw [observe, hn.signedAt_eq, en, ed]

def layered (P k : Nat) := bounded (graph P k) (stageD P k)
def layeredOut (P k : Nat) := liftTable (graph P k) (stageD P k) (outputs P k)

open CCV.MixedSchedule (Tape AtStage pad)
open CCV.MixedBridge (precision)

variable {P j a i : Nat} {hn : 3 ≤ k+1} {rs : List (Node (k+1))} {f : Tape P (k+1)}

theorem layered_correct (hp : rs.length ≤ pad P) (hs : AtStage hn P j rs (MixedSchedule.load f))
    (ha : a < rs.length) :
    TableAt (dagTrace (layered P k) (oldBits f a)) (inputEnv (oldBits f a))
      (layered P k).size (stageD P k) (precision P k) (layeredOut P k) (parent f a) :=
  lift_table (graph_correct hp hs ha).2

theorem layered_inverse (hp : rs.length ≤ pad P) (hs : AtStage hn P j rs (MixedSchedule.load f))
    (hr : rs[i]? = some (.un .inv a)) :
    InverseAt (dagTrace (layered P k) (oldBits f a)) (inputEnv (oldBits f a)) (layered P k).size
      (stageD P k) j i a rs f (layeredOut P k) := by
  have hi := (List.getElem?_eq_some_iff.mp hr).1
  have ha := hs.topo i _ hr a (by simp [Lift.Row.refs])
  exact (layered_correct hp hs (Nat.lt_trans ha hi)).inverse (Nat.lt_of_lt_of_le hi hp) hr j

/-- All gates, not only the bits in the output cones, obey this depth bound. -/
theorem layered_budget : ∃ e c, ∀ P k L, P ≤ L → k+1 ≤ L →
    let G := layered P k
    G.inputs = inputN P k ∧ G.size ≤ (L+2)^e ∧
      ∀ i, i < G.size → G.depth i ≤ c * Replay.sizeBits L ^ 3 := by
  obtain ⟨e,c,h⟩ := graph_budget
  refine ⟨e+1+e,c,?_⟩
  intro P k L hP hk G
  obtain ⟨hs,hd⟩ := h P k L hP hk
  refine ⟨rfl,?_,fun _ hi => Nat.le_trans (bounded_depth (graph P k) hi) hd⟩
  have hh : BooleanGraph.height (graph P k) (stageD P k) ≤ (graph P k).size := Nat.min_le_right _ _
  have hp : 0 < (L+2)^e := Nat.pow_pos (by omega)
  have hm := Nat.mul_le_mul_left ((L+2)^e) (by omega : 2 ≤ L+2)
  change (BooleanGraph.height (graph P k) (stageD P k)+1)*(graph P k).size ≤ _
  rw [Nat.pow_add, Nat.pow_succ]
  exact Nat.mul_le_mul (by omega) hs

#print axioms read_entry
#print axioms layered_correct
#print axioms layered_inverse
#print axioms layered_budget

end CCV.MixedKernel
