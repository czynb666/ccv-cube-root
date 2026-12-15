import CCV.Generator.Boot
import CCV.HistoryVerifier.Interact

namespace CCV.HistoryVerifier.Virtual
open Replay Generator

inductive Head (P L : Nat) where
  | off
  | par (i : Fin (P+1))
  | data (i : Fin (L+1))

variable {P L : Nat}

def bump {n : Nat} (i : Fin (n+1)) : Fin (n+1) := ⟨min n (i.val+1), by omega⟩

def Head.move (h : Head P L) : Read → Head P L
  | .hold => h
  | .close => .off
  | .params => .par 0
  | .data => .data 0
  | .next => match h with
    | .off => .off
    | .par i => .par (bump i)
    | .data i => .data (bump i)

/-- Only the proof refers to full suffixes of the virtual tape. -/
def suffix (p xs : List Bool) : Head P L → List Bool
  | .off => []
  | .par i => p.drop i.val
  | .data i => xs.drop i.val

private theorem drop_bump {n : Nat} (xs : List Bool) (hx : xs.length = n) (i : Fin (n+1)) :
    xs.drop (bump i).val = (xs.drop i.val).tail := by
  rw [List.tail_drop]
  by_cases h : i.val < n
  · simp [bump, Nat.min_eq_right h]
  · rw [List.drop_eq_nil_of_le (by unfold bump; simp; omega), List.drop_eq_nil_of_le (by omega)]

theorem move_eq (p xs : List Bool) (hx : xs.length = L) (h : Head p.length L) (m : Read) :
    suffix p xs (h.move m) = m.act p xs (suffix p xs h) := by
  cases m with
  | next =>
    cases h with
    | off => rfl
    | par i => exact drop_bump p rfl i
    | data i => exact drop_bump xs hx i
  | _ => rfl

def fetch (p : List Bool) (get : Fin L → Prog Bool) : Head p.length L → Prog (Option Bool)
  | .off => .ret none
  | .par i => .ret p[i.val]?
  | .data i => if h : i.val < L then
      (get ⟨_, h⟩).bind fun b => .ret (some b)
    else .ret none

theorem fetch_run {p xs : List Bool} (hx : xs.length = L) {get : Fin L → Prog Bool} {B : Nat}
    (hg : ∀ i : Fin L, (get i).Runs B (xs[i.val]?.getD false)) (h : Head p.length L) :
    (fetch p get h).Runs (B+3) (suffix p xs h).head? := by
  have small (x : Option Bool) := (Prog.ret_run x).mono (show width (Option Bool) ≤ B+3 from
    Nat.le_trans (by decide : width (Option Bool) ≤ 3) (Nat.le_add_left ..))
  cases h with
  | off => exact small none
  | par i => simpa [fetch, suffix] using small p[i.val]?
  | data i =>
    rw [fetch, suffix, List.head?_drop]
    split
    next hi =>
      have r := (hg ⟨_, hi⟩).bind (k := fun b => Prog.ret (some b)) (Prog.ret_run _)
      have e : i.val < xs.length := by omega
      rw [List.getElem?_eq_getElem e]
      simp only [List.getElem?_eq_getElem e, Option.getD_some] at r
      exact r.mono (Nat.max_le.mpr ⟨Nat.le_add_right .., Nat.le_add_left ..⟩)
    next hi => rw [List.getElem?_eq_none (by omega)]; exact small none

/-- The replay work stacks and PC, with no field for the data string. -/
structure Bank (g : Gen) where
  pc : PC g
  root : List Bool
  a : List Bool
  b : List Bool
  past : List Frame
  todo : List Frame

inductive Susp (f g : Gen) (P L : Nat) where
  | addr (u : f.Cfg)
  | eval (s : Bank g) (h : Head P L)

variable {f g : Gen}

def Bank.fill (s : Bank g) (r : List Bool) : State g :=
  ⟨s.pc, s.root, s.a, s.b, s.past, s.todo, r⟩

def Bank.apply (s : Bank g) (i : Instr g) : Bank g :=
  ⟨i.pc, i.root.act s.root, i.a.act s.a, i.b.act s.b, i.past.act s.past, i.todo.act s.todo⟩

def inflate (p xs : List Bool) : Susp f g P L → Boot.Cfg f g
  | .addr u => .address u
  | .eval s h => .eval (s.fill (suffix p xs h))

def resume (v : Susp f g P L) (b : Option Bool) : Susp f g P L ⊕ Bool :=
  match v with
  | .addr (.stopped .inp w) => .inl (.eval ⟨.flip, w, [], [], [], []⟩ .off)
  | .addr u => match f.step u with
    | some t => .inl (.addr t)
    | none => .inr false
  | .eval s h =>
    match dispatch g s.pc s.root.head? s.a.head? s.b.head? s.past.head? s.todo.head? b with
    | some i => .inl (.eval (s.apply i) (h.move i.read))
    | none => .inr ((answer (s.fill [])).getD false)

def cursor : Susp f g P L → Head P L
  | .addr _ => .off
  | .eval _ h => h

theorem forward {p xs : List Bool} (hx : xs.length = L) (v : Susp f g p.length L)
    {t : Boot.Cfg f g} (e : Boot.next p xs (inflate p xs v) = some t) :
    ∃ u, resume v (suffix p xs (cursor v)).head? = .inl u ∧ inflate p xs u = t := by
  cases v with
  | addr u =>
    cases u with
    | stopped tag w => cases tag <;> simp [Boot.next, inflate] at e; exact ⟨_, rfl, e⟩
    | active =>
      rw [inflate, Boot.next] at e
      obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp e
      exact ⟨.addr t, by rw [resume, ht] <;> simp, rfl⟩
  | eval s h =>
    rw [inflate, Boot.next, Replay.step] at e
    obtain ⟨_, he, rfl⟩ := Option.map_eq_some_iff.mp e
    obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp he
    refine ⟨.eval (s.apply i) (h.move i.read), ?_, ?_⟩
    · simp only [Bank.fill] at hi
      rw [resume, cursor, hi]
    · rw [inflate, move_eq _ _ hx]; rfl

theorem finished {p xs root : List Bool} {v : Susp f g p.length L} {a : Bool}
    (e : inflate p xs v = .eval (final g root a)) :
    resume v (suffix p xs (cursor v)).head? = .inr a := by
  cases v with
  | addr => contradiction
  | eval s h => cases s; simp only [inflate, Bank.fill, final, leave, Boot.Cfg.eval.injEq,
      State.mk.injEq] at e; rcases e with ⟨rfl, rfl, rfl, rfl, rfl, rfl, _⟩; rfl

#print axioms fetch_run
#print axioms forward
#print axioms finished

end CCV.HistoryVerifier.Virtual
