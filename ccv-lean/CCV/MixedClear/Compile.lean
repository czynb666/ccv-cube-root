import CCV.MixedClear.Build
import CCV.MixedDag.Compile

namespace CCV.MixedClear
open Sharing Replay MixedSeries MixedBridge

/-- Observable words in a concrete Boolean DAG. -/
structure Answer (C : Dag) (xs : List Bool) (d m n b : Nat) (a : Bus × MixedDag.Lines)
    (R : System Fraction) : Prop where
  den : DivBus C (width n b) d a.1
  value : busValue C xs (width n b) a.1 = common n R
  vec : MixedDag.VecAt C xs d (width n b) n a.2 (solve m n (integer m n R))

variable {C : Dag} {xs : List Bool} {ρ : Env} {d m n b : Nat} {p : System Port}
  {R : System Fraction} {F : System Rat} {α : Type} {u : Port} {q : Fraction}

theorem Entry.of_values (hn : DivBus C (b+2) d u.num) (hd : DivBus C (b+2) d u.den)
    (en : signedAt C xs (b+2) u.num = q.num) (ed : busValue C xs (b+2) u.den = q.den)
    (hq : 0 < q.den) : Entry (dagTrace C xs) (C.eval xs) C.size d b u q :=
  ⟨⟨_,hn.rep xs,en⟩,⟨_,hd.rep xs,ed⟩,hq⟩

theorem Entry.extend (h : Entry (dagTrace C xs) ρ C.size d b u q) (r : Pack α) :
    Entry (dagTrace (Sharing.extend C r) xs) ρ C.size d b u q := by
  obtain ⟨_,hn,en⟩ := h.num
  obtain ⟨_,hd,ed⟩ := h.den
  exact ⟨⟨_,hn.extend r,en⟩,⟨_,hd.extend r,ed⟩,h.pos⟩

theorem Inputs.extend (h : Inputs (dagTrace C xs) ρ C.size d n b p R) (r : Pack α) :
    Inputs (dagTrace (Sharing.extend C r) xs) ρ C.size d n b p R where
  u i hi := (h.u i hi).extend r
  A i hi j hj := (h.A i hi j hj).extend r
  Q i hi j hj k hk := (h.Q i hi j hj k hk).extend r

theorem compile_clear (m : Nat) (h : SmallInput n b R)
    (hp : Inputs (dagTrace C xs) ρ C.size d n b p R) :
    let f := clearB m n b p
    let G := compile C f
    let a := (f C.size).out
    Mantissa.Built C f (clearN n b) ∧ DivBus G (width n b) (d+clearD n b) a.1 ∧
      busValue G xs (width n b) a.1 = common n R ∧
      MixedDag.SystemAt G xs (d+clearD n b) (width n b) n a.2 (integer m n R) := by
  intro f G a
  obtain ⟨hs,hsafe,hg,hz,ha⟩ := compile_spec (d := C) (p := f) (x := xs)
    (clear_spec m h (hp.extend (f C.size)))
  have he := Nat.le_of_eq hs.symm
  obtain ⟨hd,ev⟩ := hz.read he
  refine ⟨⟨hs,hsafe,hg⟩,hd,ev,ha.u.read he,?_,?_⟩
  · intro i hi
    exact MixedDag.ZVec.read (ha.A i hi) he
  · intro i hi j hj
    exact MixedDag.ZVec.read (ha.Q i hi j hj) he

theorem compile_answer {f : Build (Bus × MixedDag.Lines)} {N : Nat}
    (h : Spec (dagTrace (compile C f) xs) C.size f N (fun a =>
      U (dagTrace (compile C f) xs) ρ (C.size+N) d (width n b) a.1 (common n R) ∧
      MixedDag.ZVec (dagTrace (compile C f) xs) ρ (C.size+N) d (width n b) n a.2
        (solve m n (integer m n R)))) :
    Mantissa.Built C f N ∧ Answer (compile C f) xs d m n b (f C.size).out R := by
  obtain ⟨hs,hsafe,hg,hz,hy⟩ := compile_spec (d := C) (p := f) (x := xs) h
  have he := Nat.le_of_eq hs.symm
  obtain ⟨hd,ev⟩ := hz.read he
  exact ⟨⟨hs,hsafe,hg⟩,hd,ev,hy.read he⟩

theorem compile_run_of_bounds (h : SmallInput n b R)
    (hp : Inputs (dagTrace C xs) ρ C.size d n b p R)
    (hf : MixedDag.Bounds m n (bits n b) (integer m n R)) :
    let f := runB m n b p
    Mantissa.Built C f (runN n b) ∧ Answer (compile C f) xs (d+runD n b) m n b (f C.size).out R := by
  intro f
  exact compile_answer (C := C) (f := f) (xs := xs) (run_spec_of_bounds h (hp.extend (f C.size)) hf)

/-- Compilation preserves the entire prefix, and `Built.gate` certifies that
    the backend did not need to replace any gate in the new allocation. -/
theorem compile_run (h : SmallInput n b R) (hr : Presents n R F) (ho : Ordered m n F)
    (hp : Inputs (dagTrace C xs) ρ C.size d n b p R) :
    let f := runB m n b p
    Mantissa.Built C f (runN n b) ∧ Answer (compile C f) xs (d+runD n b) m n b (f C.size).out R :=
  compile_run_of_bounds h hp (MixedBridge.fits h hr ho)

/-- A semantic readout, not a rational arithmetic gate. -/
theorem Answer.decode {a : Bus × MixedDag.Lines} {x : Series.Seq} {i : Nat}
    (ha : Answer C xs d m n b a R) (hr : Presents n R F) (ho : Ordered m n F)
    (hx : Solution n F x) (hi : i < n) :
    (signedAt C xs (width n b) (a.2 i) : Rat) / power (busValue C xs (width n b) a.1) (weight m i) = x i := by
  rw [ha.value, (ha.vec i hi).value]
  exact read_eq hr ho hx hi

#print axioms compile_clear
#print axioms compile_run
#print axioms Answer.decode

end CCV.MixedClear
