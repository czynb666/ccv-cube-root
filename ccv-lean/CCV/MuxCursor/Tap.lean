import CCV.MuxCursor.Lane
import CCV.MuxCursor.DataRoot

namespace CCV.MuxCursor.Tap
open Replay Sharing RowLayout SeriesDag SeriesDag.Dynamic Mantissa Words.Bits

def answer (s i : Nat) := Gate.bin .nand (i - s/2 - 1) (i-1)

def stride (n cap : Nat) :=
  let h := BooleanValue.rounds (min n cap)
  let a := alignWidth (Defect.bits (11*n) h) h
  ultN (rounds a) a

theorem positive (n cap : Nat) : 0 < stride n cap := slots_pos _

theorem pin_eq (w n m cap t : Nat) : Lane.data w n m cap t =
    Lane.data w n m cap 0 + t * stride n cap := by
  unfold Lane.data
  rw [Data.runB_root (Data.run_size w n m cap), Data.runB_root (Data.run_size w n m cap)]
  unfold Data.runRoot Data.testRoot stride root
  simp only [Nat.zero_mul, Nat.add_zero]
  exact Nat.add_right_comm ..

private theorem negation (src : Bus) (e : Words.Expr) (h b : Nat) :
    slot src (h+1) (.not e) b (slots (h+1)-1) = answer (slots (h+1)) (root b (h+1)) := by
  have := slots_step h
  have := slots_pos h
  rw [slot, nodeGate, ite_eq_right (by omega), ite_eq_right (by omega), answer]
  unfold root
  congr 1 <;> omega

/-- A witness locates the gate *inside* its allocation. -/
private def Located (b : Nat) (u : Pack Bus) (t s : Nat) :=
  ∃ j, j < u.size ∧ b+j = u.out t ∧ u.gate j = answer s (u.out t)

private theorem seq {α : Type} {b t s : Nat} (a : Build α) (f : α → Build Bus)
    (h : Located (b+(a b).size) (f (a b).out (b+(a b).size)) t s) :
    Located b (seqB a f b) t s := by
  obtain ⟨j, hj, he, hg⟩ := h
  refine ⟨(a b).size+j, Nat.add_lt_add_left hj _, (Nat.add_assoc ..).symm.trans he, ?_⟩
  simpa only [seqB, ite_eq_right (show ¬ (a b).size+j < (a b).size by omega),
    Nat.add_sub_cancel_left] using hg

private theorem comparisons (b H w : Nat) (x : Bus) (y : Nat → Bus) {m t : Nat} (ht : t < m) :
    Located b (parB m (ultN H w) (fun i => ultB H w x (y i)) b) t (ultN H w) := by
  let s := ultN H w
  have hs : 0 < s := slots_pos _
  have hr : s-1 < s := by omega
  obtain ⟨hq, hj⟩ := lane_unpack t hr
  refine ⟨t*s+(s-1), lane_bound ht hr, (Nat.add_assoc ..).symm, ?_⟩
  change (ultB H w x (y ((t*s+(s-1))/s)) (b+(t*s+(s-1))/s*s)).gate ((t*s+(s-1))%s) = _
  rw [hq, hj]
  exact negation (arithSrc w x (y t) 0) (Words.ule H w (rhsPorts w) Words.Expr.var) (2*H+4) (b+t*s)

private theorem run (b h : Nat) (p : Pins) {m t : Nat} (ht : t < m) :
    let a := alignWidth (Defect.bits m h) h
    Located b (runB m h p b) t (ultN (rounds a) a) := by
  intro a
  unfold runB testB
  apply seq
  apply seq
  apply seq
  exact comparisons _ _ _ _ _ ht

private theorem before {D : Dag} {a : Build Bus} {f : Bus → Build Bus} {t s N : Nat}
    (hb : Built D (seqB a f) N) (h : Located D.size (a D.size) t s) :
    (compile D (seqB a f)).gate ((a D.size).out t) = answer s ((a D.size).out t) := by
  have le : (a D.size).size ≤ N := by
    have eq := Nat.add_left_cancel (show D.size + (seqB a f D.size).size = D.size + N from hb.size)
    rw [← eq]
    exact Nat.le_add_right ..
  obtain ⟨j, hj, he, hg⟩ := h
  have hg' := hb.gate j (Nat.lt_of_lt_of_le hj le)
  rw [he, seqB] at hg'
  exact hg'.trans ((ite_eq_left hj).trans hg)

/-- The data tap itself is the physical NAND at the `ultB` root. -/
theorem gate (w m cap : Nat) {n t : Nat} (ht : t < 11*n) :
    (Encoded.graph w n m cap).gate (Lane.data w n m cap t) =
      answer (stride n cap) (Lane.data w n m cap t) := by
  let D := circuit w n m cap
  let h := BooleanValue.rounds (min n cap)
  let p := pins n (terminal w n m)
  let a := runB (11*n) h p
  have e := before (D := D) (a := a) (t := t) (s := stride n cap)
    (f := fun r => parB (2*n) (Encoded.muxN (11*n)) fun i =>
      Encoded.muxB (11*n) (portBus n (terminal w n m) i) r)
    (N := Encoded.finishN n (min n cap)) (Encoded.graph_built w n m cap).1 (run D.size h p ht)
  rw [show D.size = inputs w n m + RowLayout.cost w n m from (size_exact w n m cap).2] at e
  exact e

#print axioms pin_eq
#print axioms gate

end CCV.MuxCursor.Tap
