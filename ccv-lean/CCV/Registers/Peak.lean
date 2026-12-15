import CCV.Registers.Compile

namespace CCV.Registers

open CCV.Replay CCV.Generator

variable {d i w S : Nat} {p : List Bool} {q : Option Bool} {j : Fin d} {a : Query d} {g : Gate}

private theorem cmd_prefix {c : Cmd} {addr : List Bool} {t : Store}
    (h : Exec p q S c ⟨p, addr, []⟩ t) (tail : Cmd) (k : Prog) :
    let M := (Prog.pre (.seq c tail) k).compile
    ∃ z, Run M.step M.cost S (M.start p q addr) z ∧ M.cost z = t.cost := by
  intro M
  have hc := (Prog.pre (.seq c tail) k).contains
  rw [Prog.width, Prog.emit] at hc
  have first := hc.split.1
  rw [Cmd.width, Cmd.emit] at first
  obtain ⟨head, rest⟩ := first.split
  have fit := rest.fit
  have lt := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right tail.pos) fit
  have r := h.run head lt
  have zero : label M.first 0 = M.first := by
    apply Fin.ext
    exact label_val _ (Prog.pre (.seq c tail) k).pos
  refine ⟨atPC M p q (0+c.width) t, ?_, rfl⟩
  change Run M.step M.cost S (atPC M p q 0 ⟨p, addr, []⟩) (atPC M p q (0+c.width) t) at r
  simpa only [atPC, zero, Gen.start] using r

/-- Every run first reaches a state with the expanded register file and one
    scan flag. This lower bound is for this particular translation only. -/
theorem Query.required {tag : Tag} {out : List Bool}
    (run : Run (a.gen j).step (a.gen j).cost S ((a.gen j).start p q (word w i))
      ((a.gen j).stop tag out)) : d*w+1 ≤ S := by
  have h := (enter j).code_exec (p := p) (q := q) (S := d*w+1) false
    (cols w (fun _ => i)) Nat.zero_lt_one (by
      rw [cols_length, Nat.max_eq_right (Nat.zero_lt_of_lt j.isLt)]; exact Nat.le_refl _)
  rw [single_word, enter_rows] at h
  obtain ⟨z, hr, hz⟩ := cmd_prefix h Control.pop a.lower
  obtain ⟨_, it, _⟩ := hr.to_iter
  have le := run.cost_le_of_terminal rfl it
  simpa only [Store.cost, memory_length, List.length_singleton] using
    Nat.le_trans (Nat.le_of_eq hz.symm) le

theorem Yields.run_iff (h : Yields (num p) w a (start j i) g) (hi : i < 2^w)
    (hp : num p < 2^w) (tag : Tag) (out : List Bool) :
    Run (a.gen j).step (a.gen j).cost S ((a.gen j).start p q (word w i)) ((a.gen j).stop tag out) ↔
      tag = g.tag ∧ out = g.out w q ∧ d*w+1 ≤ S := by
  constructor
  · intro e
    have same := e.terminal_unique (h.run (q := q) hi hp (Nat.le_refl _)) rfl rfl
    unfold Gen.stop at same
    cases same
    exact ⟨rfl, rfl, Query.required e⟩
  · rintro ⟨rfl,rfl,le⟩; exact h.run hi hp le

theorem Yields.exact_peak (h : Yields (num p) w a (start j i) g) (hi : i < 2^w)
    (hp : num p < 2^w) (q : Option Bool) :
    let M := a.gen j
    ∃ t, Run.iter M.step (M.start p q (word w i)) t = some (M.stop g.tag (g.out w q)) ∧
      Run.peak M.step M.cost (M.start p q (word w i)) t = d*w+1 := by
  obtain ⟨t, ht, le⟩ := (h.run (q := q) hi hp (Nat.le_refl _)).to_iter
  exact ⟨t, ht, Nat.le_antisymm le (Query.required (Run.of_iter ht (Nat.le_refl _)))⟩

#print axioms Query.required
#print axioms Yields.run_iff
#print axioms Yields.exact_peak

end CCV.Registers
