import CCV.Registers.Columns

namespace CCV.Registers

open CCV.Replay CCV.Generator

variable {d : Nat}

def memory (p : List Bool) (w : Nat) (s : Bank d) : Store := ⟨p, pack (cols w s), []⟩

theorem cols_length (w : Nat) (s : Bank d) : (cols w s).length = w := by
  induction w generalizing s <;> simp [cols, *]

theorem memory_length (w : Nat) (s : Bank d) : (pack (cols w s)).length = d*w := by
  induction w generalizing s with
  | zero => simp [cols, pack]
  | succ w ih =>
    unfold pack at *
    simp only [cols, List.flatMap_cons, List.length_append, List.length_ofFn, ih, Nat.mul_succ]
    omega

theorem memory_cost (p : List Bool) (w : Nat) (s : Bank d) : (memory p w s).cost = d*w :=
  memory_length w s

/-- Expand the input address to one selected lane; all other lanes start empty. -/
def enter (j : Fin d) : Sweep 1 d where
  emit _ x _ i := if i = j then x 0 else false
  next _ _ _ := false

def leave (j : Fin d) : Sweep d 1 where
  emit _ x _ _ := x j
  next _ _ _ := false

theorem single_word (w : Nat) (i : Nat) : pack (cols w (d := 1) (fun _ => i)) = word w i := by
  induction w generalizing i with
  | zero => rfl
  | succ w ih =>
    unfold pack at *
    simp only [cols, word, List.flatMap_cons, List.ofFn_succ, List.ofFn_zero, List.singleton_append, ih]

theorem enter_rows (j : Fin d) (p : List Bool) (w i : Nat) :
    (enter j).rows false (cols w (fun _ => i)) p = cols w (start j i) := by
  induction w generalizing p i with
  | zero => rfl
  | succ w ih =>
    rw [cols, Sweep.rows, cols, show (enter j).next _ _ _ = false from rfl, ih]
    congr 1
    · funext a; by_cases e : a = j <;> simp [enter, start, put, e]
    · congr 1
      funext a; by_cases e : a = j <;> simp [start, put, e]

theorem leave_rows (j : Fin d) (p : List Bool) (w : Nat) (s : Bank d) :
    (leave j).rows false (cols w s) p = cols w (fun _ => s j) := by
  induction w generalizing p s with
  | zero => rfl
  | succ w ih =>
    rw [cols, Sweep.rows, cols, show (leave j).next _ _ _ = false from rfl, ih]
    rfl

#print axioms single_word
#print axioms enter_rows
#print axioms leave_rows

end CCV.Registers
