import CCV.Registers.Slots
import CCV.Registers.Recipes

namespace CCV.Registers.Decode

open CCV.Sharing CCV.Replay

/-- A fixed prefix of nine registers. Arbitrary additional lanes can belong
    to the layout-specific code before and after the decoder. -/
def r (d : Nat) (i : Fin 9) : Fin (d+9) := ⟨i.val, by omega⟩

variable {d n w k i : Nat} {s : Bank (d+9)} {a : Layers}

structure Header (a : Layers) (i : Nat) (s : Bank (d+9)) : Prop where
  addr : s (r d 0) = i
  inputs : s (r d 1) = a.inputs
  width : s (r d 2) = a.width
  height : s (r d 3) = a.height

def fields (s : Bank (d+9)) (cells t u j b : Nat) :=
  put (put (put (put (put s (r d 4) cells) (r d 5) u) (r d 6) t) (r d 7) j) (r d 8) b

def split (d : Nat) : Stmt (d+9) :=
  .seq (.slotsOf (r d 4) (r d 7) (.reg (r d 3))) <|
  .seq (Recipes.mul (r d 5) (r d 7) (.reg (r d 2)) (.reg (r d 4))) <|
  .seq (.sub (r d 7) (.reg (r d 0)) (.reg (r d 1)) false) <|
  .seq (Recipes.divMod (r d 6) (r d 7) (.reg (r d 7)) (.reg (r d 5))) <|
  .seq (Recipes.divMod (r d 5) (r d 7) (.reg (r d 7)) (.reg (r d 4)))
    (.sub (r d 8) (.reg (r d 0)) (.reg (r d 7)) false)

private theorem reg_ne {i j : Fin 9} (h : i ≠ j) : r d i ≠ r d j :=
  fun e => h (Fin.ext (congrArg (fun z : Fin (d+9) => z.val) e))

private theorem arg_ne {i j : Fin 9} (h : i ≠ j) : Arg.reg (r d i) ≠ .reg (r d j) :=
  fun e => reg_ne h (Arg.reg.inj e)

theorem split_runs (hf : Fits w s) (hs : slots (s (r d 3)) < 2^w)
    (hm : s (r d 2) * slots (s (r d 3)) < 2^w) :
    let cells := slots (s (r d 3))
    let pitch := s (r d 2) * cells
    let z := s (r d 0) - s (r d 1)
    let j := z % pitch % cells
    Runs n w (split d) s (fields s cells (z/pitch) (z%pitch/cells) j (s (r d 0)-j)) := by
  intro cells pitch z j
  have hz : z < 2^w := Nat.lt_of_le_of_lt (Nat.sub_le _ _) (hf (r d 0))
  have hr : z % pitch < 2^w := Nat.lt_of_le_of_lt (Nat.mod_le _ _) hz
  refine .seq (Runs.slotsOf (reg_ne (by decide)) (hf (r d 3)) hs) ?_
  refine .seq (Recipes.mul_runs _ _ _ _ (reg_ne (by decide)) (arg_ne (by decide))
    (arg_ne (by decide)) hs hm) (.seq .sub ?_)
  refine .seq (Recipes.divMod_runs _ _ _ _ (reg_ne (by decide)) (arg_ne (by decide))
    (arg_ne (by decide)) hz) ?_
  refine .seq (Recipes.divMod_runs _ _ _ _ (reg_ne (by decide)) (arg_ne (by decide))
    (arg_ne (by decide)) hr) (Runs.trans_eq .sub ?_)
  funext a
  by_cases h8 : a = r d 8
  · subst a; rfl
  by_cases h7 : a = r d 7
  · subst a; rfl
  by_cases h6 : a = r d 6
  · subst a; rfl
  by_cases h5 : a = r d 5
  · subst a; rfl
  by_cases h4 : a = r d 4
  · subst a; rfl
  simp only [fields, put_away h8, put_away h7, put_away h6, put_away h5, put_away h4]

/-- An actual internal address rules out empty layers. Space for the whole
    allocation with one spare code implies space for the multiplication. -/
theorem unpack (hf : Fits w s) (hh : Header a i s) (hp : a.inputs ≤ i)
    (hi : i < (a.dag k).size) (hw : (a.dag k).size < 2^w) :
    ∃ t u j, t < k ∧ u < a.width ∧ j < slots a.height ∧ i = a.base t u + j ∧
      Runs n w (split d) s (fields s (slots a.height) t u j (a.base t u)) := by
  obtain ⟨ht, hu, hj, e⟩ := a.unpack hp hi
  have hm : a.stride < 2^w := by
    rw [Layers.dag_size, Layers.size] at hw
    have := Nat.le_mul_of_pos_left a.stride (Nat.zero_lt_of_lt ht)
    omega
  have hs := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left (slots a.height) (Nat.zero_lt_of_lt hu)) hm
  have run := split_runs (n := n) hf (by rwa [hh.height]) (by rw [hh.width, hh.height]; exact hm)
  dsimp only at run
  rw [hh.height, hh.width, hh.addr, hh.inputs, ← Layers.stride] at run
  refine ⟨_,_,_,ht,hu,hj,e,?_⟩
  refine run.trans_eq ?_
  congr 1
  omega

#print axioms split_runs
#print axioms unpack

end CCV.Registers.Decode
