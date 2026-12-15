import CCV.SeriesDag.Encoded

namespace CCV.SeriesDag.Encoded.Check
open Model RowLayout

def gates (y : Bool) : List BGate := [.input 0, .const y, .cmp 0 2]
def desc (y : Bool) := (Encoding.encodeBits 2 (gates y)).getD []

private theorem parsed (y : Bool) : Encoding.decodeBits 2 3 (desc y) = some (gates y) :=
  Encoding.decodeBits_encodeBits (show Encoding.encodeBits 2 (gates y) = some (desc y) by cases y <;> rfl)

private theorem inputs (y : Bool) : Encoding.Inputs 1 (gates y) := by
  intro i a h
  have mem := List.mem_iff_getElem?.mpr ⟨i,h⟩
  simp [gates] at mem
  omega

private theorem run (x y : Bool) : ∃ s, bRun (Encoding.codeInput [x]) (gates y) = some s ∧
    s.out 1 = none ∧ s.out 4 = some (x && y) ∧ s.out 5 = some (x || y) := by
  cases x <;> cases y <;> exact ⟨_,rfl,rfl,rfl,rfl⟩

/-- One physical graph. The external input varies with x; the source
    embedded in the description varies independently with y. -/
theorem comparator (x y : Bool) :
    let C := graph 2 3 1 1
    let xs := desc y ++ [x]
    C.eval xs (flag 2 3 1) = true ∧ C.eval xs (present 2 3 1 1) = false ∧
      C.eval xs (present 2 3 1 4) = true ∧ C.eval xs (present 2 3 1 5) = true ∧
      C.eval xs (values 2 3 1 1 4) = (x && y) ∧ C.eval xs (values 2 3 1 1 5) = (x || y) := by
  obtain ⟨s,hr,h1,h4,h5⟩ := run x y
  have hc : (gates y).countP BGate.isCmp ≤ 1 := by cases y <;> decide
  have hd := parsed y
  have hx : Encoding.Inputs [x].length (gates y) := inputs y
  have hf := (accepted 2 3 1 (desc y) [x]).mpr
    ((Encoding.eval_acceptBits _ _ _ _ _ (Encoding.codeInput [x])).mpr ⟨_,hd,hx,hc,s,hr⟩)
  have hp (i : Nat) (hi : i < 6) := present_eval 1 hd hx hr (p := i) hi
  have hv := (Encoded.compiled hd hx hr hc).2.2
  exact ⟨hf.2,(hp 1 (by decide)).trans (by rw [h1]; rfl),
    (hp 4 (by decide)).trans (by rw [h4]; rfl), (hp 5 (by decide)).trans (by rw [h5]; rfl),
    (hv 4 (by decide)).trans (by rw [h4]; rfl), (hv 5 (by decide)).trans (by rw [h5]; rfl)⟩

theorem reject_cap (x y : Bool) : read 2 3 0 (desc y) [x] = none := by
  cases e : read 2 3 0 (desc y) [x] with
  | none => rfl
  | some out =>
    obtain ⟨gs,hd,_,hc,_⟩ := (read_iff _ _ _ _ _ out).mp e
    have he := Option.some.inj (hd.symm.trans (parsed y))
    subst gs
    have : (gates y).countP BGate.isCmp = 1 := by cases y <;> rfl
    omega

#print axioms comparator
#print axioms reject_cap

end CCV.SeriesDag.Encoded.Check
