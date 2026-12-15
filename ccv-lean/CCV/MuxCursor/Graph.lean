import CCV.MuxCursor.Layout

namespace CCV.MuxCursor.Graph
open Registers Replay Sharing SeriesDag SeriesDag.Encoded RowLayout IndexExpr
open CCV.IndexExpr.Shape (dim)

variable {S : Shape} {z i p j k : Nat}

theorem runs (h : InMux S z i) :
    let a := program S
    GateRuns a.gen (parameter z) (a.width z) (a.space z) i ((S.family z).gate i) :=
  (spec h).runs

theorem lane_runs (hp : p < 2*dim S.n z) (hj : j < size S z) :
    let a := program S
    GateRuns a.gen (parameter z) (a.width z) (a.space z) (idAt S z p j)
      ((S.family z).gate (idAt S z p j)) := (lane_spec hp hj).runs

theorem exact_peak (h : InMux S z i) (q : Option Bool) :
    let a := program S
    let s := a.gen.start (parameter z) q (word (a.width z) i)
    let g := (S.family z).gate i
    ∃ t, Run.iter a.gen.step s t = some (a.gen.stop g.tag (g.out (a.width z) q)) ∧
      Run.peak a.gen.step a.gen.cost s t = a.body.regs * a.width z + 1 :=
  (spec h).exact_peak q

/-- For a binary gate both reported words decode without truncation. -/
theorem parents (h : InMux S z i) {op : Op} {l r : Nat}
    (hg : (S.family z).gate i = .bin op l r) :
    let a := program S
    let W := a.width z
    let ask := fun q out => Run a.gen.step a.gen.cost (a.space z)
      (a.gen.start (parameter z) q (word W i)) (a.gen.stop (.bin op) out)
    ask none [] ∧ ask (some false) (word W l) ∧ ask (some true) (word W r) ∧
      num (word W i) = i ∧ num (word W l) = l ∧ num (word W r) = r := by
  intro a W ask
  have hi : i < 2^W := Nat.lt_of_lt_of_le (spec h).1 (Expr.fit_degree z a.radius_le)
  obtain ⟨hl, hr⟩ := (S.family z).bin_lt h.2 hg
  have run := runs h
  rw [hg] at run
  obtain ⟨ht, hf, hs⟩ := GateRuns.bin_iff.mp run
  exact ⟨ht, hf, hs, num_word hi, num_word (Nat.lt_trans hl hi), num_word (Nat.lt_trans hr hi)⟩

/-- A direct link to the final conjunct of `Encoded.realizes_iff`. -/
def Tail (S : Shape) (z : Nat) (g : Gen) (W space : Nat) : Prop :=
  let n := dim S.n z
  let w := dim S.w z
  let m := dim S.m z
  let cap := dim S.cap z
  let C := circuit w n m cap
  let a := Dynamic.runB (11*n) (BooleanValue.rounds (min n cap)) (pins n (terminal w n m))
  let tailB := fun r => parB (2*n) (muxN (11*n)) (fun p => muxB (11*n) (portBus n (terminal w n m) p) r)
  PackRuns g (parameter z) W space (C.size+(a C.size).size)
    (tailB (a C.size).out (C.size+(a C.size).size))

theorem tail_iff (S : Shape) (z : Nat) (g : Gen) (W space : Nat) :
    Tail S z g W space ↔
      ∀ i, InMux S z i → GateRuns g (parameter z) W space i ((S.family z).gate i) := by
  refine (Lane.packRuns_iff (dim S.w z) (dim S.n z) (dim S.m z) (dim S.cap z)
    W space g (parameter z)).trans ?_
  exact ⟨fun h i hi => h i hi.1 hi.2, fun h i hl hi => h i ⟨hl, hi⟩⟩

theorem packRuns_of_le (z : Nat) (hk : (program S).exponent ≤ k) :
    let a := program S
    Tail S z a.gen (k * sizeBits z) ((a.body.regs*k+1) * sizeBits z) :=
  (tail_iff S z _ _ _).mpr (fun _ h => (spec h).runs_of_le hk)

theorem packRuns (S : Shape) (z : Nat) :
    let a := program S
    Tail S z a.gen (a.width z) (a.space z) :=
  (tail_iff S z _ _ _).mpr (fun _ h => runs h)

theorem realizes_iff_of_tail {g : Gen} {W space : Nat} (ht : Tail S z g W space) :
    let n := dim S.n z
    let w := dim S.w z
    let m := dim S.m z
    let cap := dim S.cap z
    let C := circuit w n m cap
    let a := Dynamic.runB (11*n) (BooleanValue.rounds (min n cap)) (pins n (terminal w n m))
    g.Realizes (parameter z) (S.family z) W space ↔
      g.Realizes (parameter z) C W space ∧ PackRuns g (parameter z) W space C.size (a C.size) := by
  intro n w m cap C a
  exact (Encoded.realizes_iff w n m cap _ _ _ _).trans
    ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, ht⟩⟩

#print axioms runs
#print axioms lane_runs
#print axioms exact_peak
#print axioms parents
#print axioms packRuns_of_le
#print axioms packRuns
#print axioms realizes_iff_of_tail

end CCV.MuxCursor.Graph
