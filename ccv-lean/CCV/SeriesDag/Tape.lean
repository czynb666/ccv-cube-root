import CCV.SeriesDag.Eval

namespace CCV.SeriesDag
open Sharing Series

variable {v : Trace} {ρ x : Env} {B m base b d : Nat} {g : Nat → Row} {xs : List Bool}
  {p : Pins} {desc : Bus} {q : Mantissa.Lines} {G : Defect.Net}

theorem Knows.congr {f : Nat → Row} (h : Knows v ρ b d m p g) (e : ∀ i, i < m → g i = f i) :
    Knows v ρ b d m p f where
  plus i hi := by rw [← e i hi]; exact h.plus i hi
  minus i hi := by rw [← e i hi]; exact h.minus i hi
  inv i hi j hj := by rw [← e i hi]; exact h.inv i hi j hj
  lhs i hi j hj := by rw [← e i hi]; exact h.lhs i hi j hj
  rhs i hi j hj := by rw [← e i hi]; exact h.rhs i hi j hj

/-- The same engine works for every ordered circuit represented on the input
    prefix. Only the represented rows, not the tail of either function, matter. -/
theorem binary_block (hg : Defect.Ordered G m) (hu : Defect.tau B ≤ 1/32)
    (hb : layoutBits m ≤ base) (he : ∀ i, i < m → readLayout m (inputEnv xs) i = layout G i) :
    Mantissa.SeriesBlock xs base G m B (binaryB B m id) (binaryN B m) (binaryD B m) := by
  intro v hx
  refine withLayout_computes (prep := decodeB m id) (N := decodeN m) (D := decodeD m) hg hu ?_
  intro b h
  apply (decode_spec (ρ := inputEnv xs) ((hx.take hb).mono h (Nat.le_refl 0))).map
  intro p hp
  rw [Nat.zero_add] at hp
  exact hp.congr he

theorem compile_output {C : Replay.Dag} {a : Build Mantissa.Lines} {N : Nat} {y : IVec}
    (h : Spec (dagTrace (compile C a) xs) C.size a N
      (fun u => Output (dagTrace (compile C a) xs) ρ (C.size+N) d B m u y)) :
    Mantissa.Built C a N ∧ ∀ i, i < m →
      DivBus (compile C a) (width B m) d ((a C.size).out i) ∧
      signedAt (compile C a) xs (width B m) ((a C.size).out i) = y i := by
  obtain ⟨hn,hs,hg,hr⟩ := compile_spec (d := C) (x := xs) (p := a) h
  refine ⟨⟨hn,hs,hg⟩,?_⟩
  intro i hi
  obtain ⟨_,hu,he⟩ := hr i hi
  exact ⟨fun j hj => ⟨Nat.lt_of_lt_of_le (hu j hj).lt (Nat.le_of_eq hn.symm), (hu j hj).depth⟩,
    hu.signedAt_eq.trans he⟩

/-- A pre-existing circuit can supply both the binary layout and the weights. -/
theorem compile_binary {C : Replay.Dag} (hd : DivBus C (layoutBits m) d desc)
    (hq : ∀ i, i < m → DivBus C B d (q i))
    (ht : Topo m (readLayout m (fun j => C.eval xs (desc j)))) :
    let f := readLayout m (fun j => C.eval xs (desc j))
    let w := fun i => (busValue C xs B (q i) : Int)
    let a := binaryB B m desc q
    let D := compile C a
    Mantissa.Built C a (binaryN B m) ∧ ∀ i, i < m →
      DivBus D (width B m) (d+binaryD B m) ((a C.size).out i) ∧
      signedAt D xs (width B m) ((a C.size).out i) = ievaluate B m f w i := by
  intro f w a D
  let t := a C.size
  have hd' : Rep (dagTrace D xs) (fun j => C.eval xs (desc j)) C.size d
      (layoutBits m) desc Words.Expr.var := by
    intro j hj
    have r := (hd.rep xs).extend t j hj
    exact ⟨r.lt,r.eval,r.depth⟩
  have hq' : Mantissa.Codes (dagTrace D xs) (C.eval xs) C.size d B m q w :=
    fun i hi => ⟨_,⟨_,((hq i hi).rep xs).extend t,rfl⟩,rfl⟩
  exact compile_output (C := C) (a := a) (xs := xs) (binary_spec ht hd' hq')

theorem tape_codes (hx : Rep v x b d (tapeBits B m) id Words.Expr.var) :
    Mantissa.Codes v x b d B m (tapeWeights B m) (readWeights B m x) := by
  intro i hi
  refine ⟨_,⟨fun j => .var (tapeWeights B m i j),?_,rfl⟩,rfl⟩
  exact fun j hj => hx _ (Nat.add_lt_add_left (lane_bound hi hj) (layoutBits m))

theorem tape_spec (ht : Topo m (readLayout m x))
    (hx : Rep v x (tapeBits B m) 0 (tapeBits B m) id Words.Expr.var) :
    Spec v (tapeBits B m) (tapeB B m) (binaryN B m) (fun u =>
      Output v x (tapeBits B m+binaryN B m) (binaryD B m) B m u
        (ievaluate B m (readLayout m x) (readWeights B m x))) := by
  have h := binary_spec ht (hx.take (Nat.le_add_right (layoutBits m) (m*B))) (tape_codes hx)
  rwa [Nat.zero_add] at h

/-- Allocation and legality are independent of whether a particular tape is topological. -/
theorem tape_built (B m : Nat) : Mantissa.Built (inputsDag (tapeBits B m)) (tapeB B m) (binaryN B m) := by
  have ht : Topo m (readLayout m (inputEnv [])) := fun _ _ => True.intro
  have h := tape_spec ht (inputs_rep (tapeBits B m) (tapeB B m) [])
  obtain ⟨hn,hs,hg,_⟩ := compile_spec (d := inputsDag (tapeBits B m)) (p := tapeB B m) (x := []) h
  exact ⟨hn,hs,hg⟩

/-- The actual output bits agree with both the integer program and the independent
    row-major rational recurrence. All addresses depend only on B and m. -/
theorem tape_correct (B : Nat) (ht : Topo m (readLayout m (inputEnv xs))) :
    let g := readLayout m (inputEnv xs)
    let w := readWeights B m (inputEnv xs)
    let C := tapeDag B m
    let W := width B m
    ∀ i, i < m → DivBus C W (binaryD B m) (tapeOut B m i) ∧
      signedAt C xs W (tapeOut B m i) = ievaluate B m g w i ∧
      decode (outputScale B m) (signedAt C xs W (tapeOut B m i)) =
        Ratio.poly B (Ratio.coeffs B m (exportRows g) (fromCodes B w) i) := by
  intro g w C W i hi
  have hx := inputs_rep (tapeBits B m) (tapeB B m) xs
  have ho := compile_output (C := inputsDag (tapeBits B m)) (a := tapeB B m) (xs := xs)
    (tape_spec ht hx)
  have eq := (ho.2 i hi).2
  refine ⟨(ho.2 i hi).1,eq,?_⟩
  exact (congrArg (decode (outputScale B m)) eq).trans
    ((verified_codes ht ((tape_codes hx).valid g)).result i hi)

#print axioms binary_block
#print axioms compile_binary
#print axioms tape_built
#print axioms tape_correct

end CCV.SeriesDag
