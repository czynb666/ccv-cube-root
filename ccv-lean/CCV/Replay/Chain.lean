import CCV.Replay.Uniform
import CCV.Replay.Peak

namespace CCV.Replay.Chain

/-- The DAG `Dag.tied n` has both pins of gate `i+1` wired to gate `i`.
    State 0 borrows, state 1 restores the all-zero input address, state 2
    either returns the decremented address or drains it for a tag query. -/
def machine : Gen where
  states := 3
  first := 0
  table k q _ a b :=
    match k.val with
    | 0 =>
      match a with
      | none => .go 1 .stay .keep .keep
      | some false => .go 0 .stay .pop (.push true)
      | some true => .go 2 .stay .pop (.push false)
    | 1 =>
      match b with
      | none => .finish .inp
      | some _ => .go 1 .stay (.push false) .pop
    | _ =>
      match q with
      | none =>
        match a, b with
        | some _, _ => .go 2 .stay .pop .keep
        | none, some _ => .go 2 .stay .keep .pop
        | none, none => .finish (.bin .and)
      | some _ =>
        match b with
        | some v => .go 2 .stay (.push v) .pop
        | none => .finish (.bin .and)

private def cfg (p : List Bool) (q : Option Bool) (k : Fin 3) (a b : List Bool) : machine.Cfg :=
  .active p p q k a b

private abbrev Path := Run machine.step machine.cost
private def out (q : Option Bool) (a : List Bool) : List Bool :=
  match q with | none => [] | some _ => a

private theorem zero_snoc (w : Nat) : word (w + 1) 0 = word w 0 ++ [false] := by
  induction w with
  | zero => rfl
  | succ w ih => exact congrArg (false :: ·) ih

variable (p : List Bool) (q : Option Bool) {s : Nat}

private theorem fill (a b : List Bool) (hb : a.length + b.length ≤ s) :
    Path s (cfg p q 1 a b) (machine.stop .inp (word b.length 0 ++ a)) := by
  induction b generalizing a with
  | nil => exact .single rfl hb hb
  | cons v b ih =>
    rw [List.length_cons, zero_snoc, List.append_assoc, List.singleton_append]
    exact .cons rfl hb (ih (false :: a) (by simp only [List.length_cons] at *; omega))

private theorem zero (w : Nat) (b : List Bool) (hb : w + b.length ≤ s) :
    Path s (cfg p q 0 (word w 0) b) (machine.stop .inp (word (w + b.length) 0)) := by
  induction w generalizing b with
  | zero =>
    have r := fill p q [] b hb
    simp only [List.append_nil] at r
    rw [Nat.zero_add]
    exact .cons rfl hb r
  | succ w ih =>
    have hs : machine.cost (cfg p q 0 (word (w + 1) 0) b) ≤ s := by
      simpa [cfg, Gen.cost] using hb
    rw [Nat.succ_add, ← Nat.add_succ]
    exact .cons rfl hs (ih (true :: b) (by simp only [List.length_cons]; omega))

private theorem drain (a b : List Bool) (hb : a.length + b.length ≤ s) :
    Path s (cfg p none 2 a b) (machine.stop (.bin .and) []) := by
  induction a with
  | cons v a ih => exact .cons rfl hb (ih (by simp only [List.length_cons] at hb; omega))
  | nil =>
    induction b with
    | nil => exact .single rfl hb (Nat.zero_le _)
    | cons v b ih => exact .cons rfl hb (ih (by simp only [List.length_cons] at hb; omega))

private theorem restore (a b : List Bool) (hb : a.length + b.length ≤ s) :
    Path s (cfg p q 2 a b) (machine.stop (.bin .and) (out q (b.reverse ++ a))) := by
  cases q with
  | none => exact drain p a b hb
  | some v =>
    induction b generalizing a with
    | nil => exact .single rfl hb hb
    | cons u b ih =>
      rw [List.reverse_cons, List.append_assoc, List.singleton_append]
      exact .cons rfl hb (ih (u :: a) (by simp only [List.length_cons] at *; omega))

private theorem pred (w i : Nat) (b : List Bool) (hi : i + 1 < 2 ^ w) (hb : w + b.length ≤ s) :
    Path s (cfg p q 0 (word w (i + 1)) b)
      (machine.stop (.bin .and) (out q (b.reverse ++ word w i))) := by
  have hs : machine.cost (cfg p q 0 (word w (i + 1)) b) ≤ s := by
    simpa [cfg, Gen.cost] using hb
  induction w generalizing i b with
  | zero => simp at hi
  | succ w ih =>
    rw [Nat.pow_succ] at hi
    by_cases odd : i % 2 = 1
    · have e : word (w + 1) (i + 1) = false :: word w (i / 2 + 1) := by
        rw [word, show (i + 1) % 2 = 0 by omega, show (i + 1) / 2 = i / 2 + 1 by omega]
        rfl
      have hh : word (w + 1) i = true :: word w (i / 2) := by rw [word, odd]; rfl
      have t := ih (i / 2) (true :: b) (by omega) (by simp; omega) (by simp [cfg, Gen.cost]; omega)
      rw [e] at hs
      rw [e, hh]
      rw [List.reverse_cons, List.append_assoc, List.singleton_append] at t
      exact .cons rfl hs t
    · have e : word (w + 1) (i + 1) = true :: word w (i / 2) := by
        rw [word, show (i + 1) % 2 = 1 by omega, show (i + 1) / 2 = i / 2 by omega]
        rfl
      have hh : word (w + 1) i = false :: word w (i / 2) := by
        rw [word, show i % 2 = 0 by omega]; rfl
      have t := restore p q (word w (i / 2)) (false :: b) (s := s) (by simp; omega)
      rw [e] at hs
      rw [e, hh]
      rw [List.reverse_cons, List.append_assoc, List.singleton_append] at t
      exact .cons rfl hs t

theorem realizes (n : Nat) : machine.Realizes (parameter n) (Dag.tied n) (sizeBits n) (sizeBits n) := by
  intro i hi query
  cases i with
  | zero => exact zero _ query _ [] (Nat.le_refl _)
  | succ i =>
    have fit : i + 1 < 2 ^ sizeBits n := Nat.lt_trans
      (Nat.lt_trans hi (Nat.lt_succ_self (n + 1))) Nat.lt_log2_self
    have r := pred (parameter n) query _ i [] fit (Nat.le_refl _)
    cases query with
    | none => exact r
    | some v => cases v <;> exact r

theorem uniform : LogUniform machine Dag.tied 1 1 where
  gates n := by simp [Dag.tied]
  inputs n := by simp [Dag.tied]
  generate n := by simp only [Nat.one_mul]; exact realizes n

theorem implemented (n : Nat) : Implements machine (parameter n) (Dag.tied n) (sizeBits n) (sizeBits n) := by
  simpa only [Nat.one_mul] using uniform.implements n

theorem exact_peak (n : Nat) (x : List Bool) :
    let root := word (sizeBits n) n
    let init := initial machine root
    ∃ t, Run.iter (step (parameter n) x) init t = some (final machine root (x[0]?.getD false)) ∧
      Run.peak (step (parameter n) x) cost init t = 2 * sizeBits n + 4 * n := by
  obtain ⟨hd, he, _⟩ := Dag.tied_spec n x (Nat.le_refl n)
  obtain ⟨t, ht, lo, hi⟩ := (implemented n).peak_bounds x (i := n) (Nat.lt_succ_self _)
  rw [he] at ht
  rw [hd] at lo hi
  exact ⟨t, ht, Nat.le_antisymm (by rw [Nat.two_mul]; exact hi) lo⟩

#print axioms uniform
#print axioms exact_peak

end CCV.Replay.Chain
