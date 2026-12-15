import CCV.SeriesDag.Mux
import CCV.RowLayout.Fields

namespace CCV.SeriesDag.Encoded
open Sharing RowLayout CCV.SeriesDag.Dynamic Model Lift.Scalar

def finishB (n cap : Nat) (u : Grid) : Build Bus :=
  seqB (runB (11*n) (BooleanValue.rounds cap) (pins n u)) fun a =>
  parB (2*n) (muxN (11*n)) (fun i => muxB (11*n) (portBus n u i) a)

def finishN (n cap : Nat) := runN (11*n) (BooleanValue.rounds cap) + (2*n)*muxN (11*n)
def finishD (n cap : Nat) := runD (11*n) (BooleanValue.rounds cap) + muxD (11*n)

variable {v : Trace} {ρ x : Env} {b d n cap : Nat} {u : Grid} {gs : List BGate} {s : Store Bool}
  {C : Replay.Dag} {xs : List Bool}

theorem finish_spec (hf : Fields v ρ b d n u (IntegerValue.program (net x gs).rows)
    (net x gs).ports.out) (hr : bRun x gs = some s) (hn : gs.length ≤ n)
    (hc : gs.countP BGate.isCmp ≤ cap) :
    Spec v b (finishB n cap u) (finishN n cap) (fun a => ∀ i, i < 2*n →
      Bit v ρ (b+finishN n cap) (d+finishD n cap) (a i) (.lit ((s.out i).getD false))) := by
  let M := 11*n
  let h := BooleanValue.rounds cap
  let y := IntegerValue.answers (IntegerValue.program (net x gs).rows) M h
  have hm := Nat.le_trans (row_bound x gs) (Nat.mul_le_mul_left 11 hn)
  rw [finishB, finishN, finishD, ← Nat.add_assoc b, ← Nat.add_assoc d]
  refine Spec.seq (program_spec (wiring hr).1 hm hf.knows h) ?_
  intro a ha
  refine Spec.par (k := 2*n) (n := muxN M) (fun i r =>
    Bit v ρ (b+runN M h+(2*n)*muxN M) (d+runD M h+muxD M) r (.lit ((s.out i).getD false))) ?_
  intro i hi
  have e : ((net x gs).ports.out i).map y = s.out i :=
    congrFun (IntegerValue.ports_correct hr hn hc) i
  rw [← e]
  let b' := b+runN M h+i*muxN M
  have hp (j : Nat) (hj : j < 1+Series.rounds M) : Bit v ρ b' (d+runD M h)
      (portBus n u i j) (.lit (optionBit j ((net x gs).ports.out i))) :=
    (hf.port i hi j hj).mono (by unfold b'; omega) (Nat.le_add_right _ _)
  apply (mux_spec (data := a) (f := y) hp
    (fun j hj => (ha j hj).mono (Nat.le_add_right _ _) (Nat.le_refl _)) (hf.bound i)).map
  exact fun _ ht => ht.mono (Mantissa.end_lane hi _ _) (Nat.le_refl _)

private theorem compile_bits {a : Build Bus} {N : Nat}
    (hs : Spec (dagTrace (compile C a) xs) C.size a N (fun r => ∀ i, i < 2*n →
      Bit (dagTrace (compile C a) xs) ρ (C.size+N) d (r i) (.lit ((s.out i).getD false)))) :
    Mantissa.Built C a N ∧ DivBus (compile C a) (2*n) d (a C.size).out ∧
      ∀ i, i < 2*n → (compile C a).eval xs ((a C.size).out i) = (s.out i).getD false := by
  obtain ⟨hn,safe,hg,hr⟩ := compile_spec (d := C) (p := a) (x := xs) hs
  exact ⟨⟨hn,safe,hg⟩,fun i hi => ⟨Nat.lt_of_lt_of_le (hr i hi).lt (Nat.le_of_eq hn.symm),
    (hr i hi).depth⟩,fun i hi => (hr i hi).eval⟩

theorem compile_finish (hf : Fields (dagTrace C xs) ρ C.size d n u
    (IntegerValue.program (net x gs).rows) (net x gs).ports.out)
    (hr : bRun x gs = some s) (hn : gs.length ≤ n) (hc : gs.countP BGate.isCmp ≤ cap) :
    let a := finishB n cap u
    let D := compile C a
    Mantissa.Built C a (finishN n cap) ∧ DivBus D (2*n) (d+finishD n cap) (a C.size).out ∧
      ∀ i, i < 2*n → D.eval xs ((a C.size).out i) = (s.out i).getD false := by
  intro a D
  have hf' : Fields (dagTrace D xs) ρ C.size d n u (IntegerValue.program (net x gs).rows)
      (net x gs).ports.out :=
    ⟨hf.topo,hf.bound,fun i hi j hj => (hf.row i hi j hj).extend (a C.size),
      fun i hi j hj => (hf.port i hi j hj).extend (a C.size)⟩
  exact compile_bits (C := C) (xs := xs) (a := a) (finish_spec hf' hr hn hc)

#print axioms finish_spec
#print axioms compile_finish

end CCV.SeriesDag.Encoded
