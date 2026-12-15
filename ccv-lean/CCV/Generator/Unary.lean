import CCV.Generator.UnaryTape
import CCV.Generator.UnaryStride
import CCV.Generator.Compile

namespace CCV.Generator.Unary
open CCV.Replay

/-- Standalone execution of a unary address operation. The `inp` tag returns
    the whole transformed address. Embedded commands use `Exec.run`. -/
def machine (c : Cmd) : Gen := (Prog.pre c (.ret .inp)).compile

theorem machine_states (c : Cmd) : (machine c).states = c.width + 1 := rfl

theorem copies_width (c : Cmd) (k : Nat) : (copies c k).width = 1 + k * c.width := by
  induction k with
  | zero => rw [Nat.zero_mul]; rfl
  | succ k ih => rw [copies, Cmd.width, ih, Nat.succ_mul, Nat.add_assoc]

theorem perSymbol_states (c : Cmd) : (machine (perSymbol c)).states = c.width + 3 := by
  simp only [machine_states, perSymbol, Cmd.width]; omega

theorem stride_states (up : Bool) (k : Nat) : (machine (stride up k)).states = 8 + 4*k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [machine_states] at ih ⊢
    rw [stride, Cmd.width, Cmd.width, Cmd.width, show restore.width = 2 by rfl]
    omega

variable {p r : List Bool} {q : Option Bool} {w i j S : Nat} {c : Cmd}

theorem run (h : Exec p q w c ⟨p, word w i, []⟩ ⟨r, word w j, []⟩) :
    Run (machine c).step (machine c).cost w ((machine c).start p q (word w i))
      ((machine c).stop .inp (word w j)) := by
  have done : Done p q w (.pre c (.ret .inp)) ⟨p, word w i, []⟩ .inp (word w j) :=
    .pre h (.ret (by simp))
  exact done.compile

/-- Both the returned record and the minimum space follow from the actual
    finite transition table, allowing comparison against any other stopping run. -/
theorem run_iff (h : Exec p q w c ⟨p, word w i, []⟩ ⟨r, word w j, []⟩)
    (tag : Tag) (out : List Bool) :
    Run (machine c).step (machine c).cost S ((machine c).start p q (word w i))
      ((machine c).stop tag out) ↔ tag = .inp ∧ out = word w j ∧ w ≤ S := by
  constructor
  · intro e
    have same := e.terminal_unique (run h) rfl rfl
    unfold Gen.stop at same
    cases same
    exact ⟨rfl, rfl, by simpa using e.start_le⟩
  · rintro ⟨rfl, rfl, le⟩
    exact (run h).mono le

theorem exact_peak (h : Exec p q w c ⟨p, word w i, []⟩ ⟨r, word w j, []⟩) :
    ∃ n, Run.iter (machine c).step ((machine c).start p q (word w i)) n =
        some ((machine c).stop .inp (word w j)) ∧
      Run.peak (machine c).step (machine c).cost ((machine c).start p q (word w i)) n = w := by
  obtain ⟨n, ht, le⟩ := (run h).to_iter
  refine ⟨n, ht, Nat.le_antisymm le ?_⟩
  simpa using (Run.of_iter ht (cost := (machine c).cost) (Nat.le_refl _)).start_le

/-- A single table for every address width and every length of the parameter. -/
theorem shlLength_peak (p : List Bool) (q : Option Bool) (w i : Nat) :
    let g := machine (perSymbol double)
    ∃ n, Run.iter g.step (g.start p q (word w i)) n =
        some (g.stop .inp (word w (2^p.length*i))) ∧
      Run.peak g.step g.cost (g.start p q (word w i)) n = w :=
  exact_peak (exec_shlLength w i)

#print axioms copies_width
#print axioms perSymbol_states
#print axioms stride_states
#print axioms run_iff
#print axioms exact_peak
#print axioms shlLength_peak

end CCV.Generator.Unary
