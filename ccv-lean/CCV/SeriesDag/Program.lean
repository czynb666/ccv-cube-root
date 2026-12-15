import CCV.SeriesDag.StageCost
import CCV.IntegerValue

namespace CCV.SeriesDag
open Sharing Series

theorem Knows.extend {C : Replay.Dag} {xs : List Bool} {ρ : Env} {d m : Nat} {p : Pins}
    {g : Nat → Row} {α : Type} (hp : Knows (dagTrace C xs) ρ C.size d m p g) (a : Pack α) :
    Knows (dagTrace (Sharing.extend C a) xs) ρ C.size d m p g where
  plus i hi := (hp.plus i hi).extend a
  minus i hi := (hp.minus i hi).extend a
  inv i hi j hj := (hp.inv i hi j hj).extend a
  lhs i hi j hj := (hp.lhs i hi j hj).extend a
  rhs i hi j hj := (hp.rhs i hi j hj).extend a

namespace Dynamic

variable {v : Trace} {ρ : Env} {b d m : Nat} {p : Pins} {g : Nat → Row} {G : Defect.Net}
  {C : Replay.Dag} {xs : List Bool} {rs : List (Lift.Row Lift.Scalar.lang)}

def Results (v : Trace) (ρ : Env) (b d m h : Nat) (a : Bus) (g : Nat → Row) : Prop :=
  ∀ i, i < m → Bit v ρ b d (a i) (.lit (IntegerValue.answers g m h i))

theorem answers_spec (hg : IntegerValue.Padded G m) (hp : Knows v ρ b d m p (layout G)) (h : Nat) :
    Spec v b (runB m h p) (runN m h) (fun a =>
      Results v ρ (b+runN m h) (d+runD m h) m h a (layout G)) := by
  apply (run_spec hg.ordered hg.half hp h).map
  intro a ha i hi
  obtain ⟨hb,hd,he⟩ := ha i hi
  exact ⟨hb,he.trans (IntegerValue.answers_eq hg h hi).symm,hd⟩

theorem program_spec (ht : Lift.Topo rs) (hm : rs.length ≤ m)
    (hp : Knows v ρ b d m p (IntegerValue.program rs)) (h : Nat) :
    Spec v b (runB m h p) (runN m h) (fun a =>
      Results v ρ (b+runN m h) (d+runD m h) m h a (IntegerValue.program rs)) := by
  rw [IntegerValue.program_eq] at hp ⊢
  exact answers_spec (IntegerValue.padded ht hm) hp h

private theorem compile_results {a : Build Bus} {N h : Nat}
    (hs : Spec (dagTrace (compile C a) xs) C.size a N
      (fun u => Results (dagTrace (compile C a) xs) ρ (C.size+N) d m h u g)) :
    Mantissa.Built C a N ∧ DivBus (compile C a) m d (a C.size).out ∧
      ∀ i, i < m → (compile C a).eval xs ((a C.size).out i) = IntegerValue.answers g m h i := by
  obtain ⟨hn,safe,hg,hr⟩ := compile_spec (d := C) (p := a) (x := xs) hs
  exact ⟨⟨hn,safe,hg⟩,fun i hi => ⟨Nat.lt_of_lt_of_le (hr i hi).lt (Nat.le_of_eq hn.symm),
    (hr i hi).depth⟩,fun i hi => (hr i hi).eval⟩

/-- A fixed continuation circuit after any physical layout producer. Even
    the quantizers get their parent masks from that producer. -/
theorem compile_program (ht : Lift.Topo rs) (hm : rs.length ≤ m)
    (hp : Knows (dagTrace C xs) ρ C.size d m p (IntegerValue.program rs)) (h : Nat) :
    let a := runB m h p
    let D := compile C a
    Mantissa.Built C a (runN m h) ∧ DivBus D m (d+runD m h) (a C.size).out ∧
      ∀ i, i < m → D.eval xs ((a C.size).out i) = IntegerValue.answers (IntegerValue.program rs) m h i :=
  compile_results (C := C) (xs := xs) (a := runB m h p)
    (program_spec ht hm (hp.extend (runB m h p C.size)) h)

theorem compile_answers (hg : IntegerValue.Padded G m)
    (hp : Knows (dagTrace C xs) ρ C.size d m p (layout G)) (h : Nat) :
    let a := runB m h p
    let D := compile C a
    Mantissa.Built C a (runN m h) ∧ DivBus D m (d+runD m h) (a C.size).out ∧
      ∀ i, i < m → D.eval xs ((a C.size).out i) = IntegerValue.answers (layout G) m h i :=
  compile_results (C := C) (xs := xs) (a := runB m h p)
    (answers_spec hg (hp.extend (runB m h p C.size)) h)

#print axioms answers_spec
#print axioms program_spec
#print axioms compile_program
#print axioms compile_answers

end Dynamic
end CCV.SeriesDag
