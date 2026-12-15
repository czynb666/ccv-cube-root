import CCV.Generator.Compile
import CCV.Replay.Uniform

namespace CCV.Generator.Boot

open CCV.Replay

/-- Two fixed controls. The first runs an address generator; its output
    tape is the evaluator's root tape, not a natural number register. -/
inductive Cfg (f g : Gen) where
  | address (s : f.Cfg)
  | eval (s : State g)

variable {f g : Gen} {p x addr : List Bool} {s t : Cfg f g} {S : Nat}

def start (f g : Gen) (p addr : List Bool) : Cfg f g := .address (f.start p none addr)

def next (p x : List Bool) : Cfg f g → Option (Cfg f g)
  | .address (.stopped tag result) =>
    match tag with
    | .inp => some (.eval (initial g result))
    | _ => none
  | .address u@(.active ..) => (f.step u).map .address
  | .eval u => (step p x u).map .eval

/-- Projection to the same physical tapes for both phases. The address
    phase uses only root and aux. `pc` and `rest` are irrelevant to cost. -/
def tapes : Cfg f g → State g
  | .address (.active _ _ _ _ a b) => ⟨.flip, a, [], b, [], [], []⟩
  | .address (.stopped _ a) => initial g a
  | .eval u => u

def live (s : Cfg f g) := cost (tapes s)

def height (z : Tape) (s : Cfg f g) := z.height (tapes s)

def used (z : Tape) (p x : List Bool) (s : Cfg f g) (n k : Nat) : Prop :=
  ∃ m, m ≤ n ∧ ∃ u, Run.iter (next p x) s m = some u ∧ k ≤ height z u

def bits (z : Tape) (p x : List Bool) (s : Cfg f g) (n : Nat) :=
  (z.payload + 1) * (Run.peak (next p x) (height z) s n + 1)

def workspace (p x : List Bool) (s : Cfg f g) (n : Nat) :=
  bits .root p x s n + bits .main p x s n + bits .aux p x s n +
    bits .past p x s n + bits .todo p x s n

theorem used_iff (z : Tape) (n k : Nat) :
    used z p x s n k ↔ k ≤ Run.peak (next p x) (height z) s n := by
  constructor
  · rintro ⟨m, hm, u, he, hk⟩
    exact Nat.le_trans hk (Run.le_peak hm he)
  · intro hk
    obtain ⟨m, hm, u, he, hu⟩ := Run.peak_attained (next p x) (height z) s n
    exact ⟨m, hm, u, he, hu.symm ▸ hk⟩

theorem workspace_le (p x : List Bool) (s : Cfg f g) (n : Nat) :
    workspace p x s n ≤ 9 * Run.peak (next p x) live s n + 16 := by
  have h (z : Tape) : z.payload * Run.peak (next p x) (height z) s n ≤
      Run.peak (next p x) live s n := by
    obtain ⟨i, hi, u, e, hu⟩ := Run.peak_attained (next p x) (height z) s n
    rw [← hu]
    exact Nat.le_trans (z.charged (tapes u)) (Run.le_peak (cost := live) hi e)
  have hr := h .root
  have hm := h .main
  have ha := h .aux
  have hp := h .past
  have ht := h .todo
  simp only [workspace, bits, Tape.payload] at *
  omega

theorem address_live (u : f.Cfg) : live (g := g) (.address u) = f.cost u := by
  cases u <;> rfl

theorem address_step {u v : f.Cfg} (h : f.step u = some v) :
    next (g := g) p x (.address u) = some (.address v) := by
  cases u with
  | stopped => contradiction
  | active => rw [next, h]; rfl

theorem next_head (h : next p x s = some t) (z : Tape) :
    height z t ≤ height z s + 1 ∧ height z s ≤ height z t + 1 := by
  cases s with
  | eval u =>
    rw [next] at h
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
    exact step_head hv z
  | address u =>
    cases u with
    | stopped tag a =>
      cases tag <;> simp [next] at h
      subst t
      exact ⟨Nat.le_succ _, Nat.le_succ _⟩
    | active param rest q k a b =>
      rw [next] at h
      obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [Gen.step] at hv
      cases he : f.table k q rest.head? a.head? b.head? with
      | go k' m u v' =>
        rw [he] at hv
        cases hv
        have edit (e : Gen.Edit) (l : List Bool) :
            (e.apply l).length ≤ l.length + 1 ∧ l.length ≤ (e.apply l).length + 1 := by
          cases e <;> cases l <;> simp [Gen.Edit.apply] <;> omega
        cases z
        · exact edit u a
        · exact ⟨Nat.le_succ _, Nat.le_succ _⟩
        · exact edit v' b
        · exact ⟨Nat.le_succ _, Nat.le_succ _⟩
        · exact ⟨Nat.le_succ _, Nat.le_succ _⟩
      | finish tag =>
        rw [he] at hv
        cases b <;> cases hv <;> exact ⟨Nat.le_succ _, Nat.le_succ _⟩

theorem run {D : Dag} {space w i B : Nat}
    (hf : Run f.step f.cost S (f.start p none addr) (f.stop .inp (word w i)))
    (hg : Implements g p D w space) (x : List Bool) (hi : i < D.size)
    (hs : S ≤ B) (hb : w + space + 4 * D.depth i ≤ B) :
    Run (next p x) live B (start f g p addr) (.eval (final g (word w i) (D.eval x i))) := by
  have a : Run (next p x) live B (start f g p addr) (.address (f.stop .inp (word w i))) :=
    hf.map (Cfg.address (g := g)) (fun _ _ e => address_step e)
      (fun u hu => by rw [address_live]; exact Nat.le_trans hu hs)
  have b : Run (next p x) live B (.eval (initial g (word w i)))
      (.eval (final g (word w i) (D.eval x i))) :=
    (hg.run x hi).map (Cfg.eval (f := f)) (fun _ _ e => by rw [next, e]; rfl)
      (fun _ hu => Nat.le_trans hu hb)
  exact a.trans (.cons rfl a.end_le b)

theorem evaluate {D : Dag} {space w i B : Nat}
    (hf : Run f.step f.cost S (f.start p none addr) (f.stop .inp (word w i)))
    (hg : Implements g p D w space) (x : List Bool) (hi : i < D.size)
    (hs : S ≤ B) (hb : w + space + 4 * D.depth i ≤ B) :
    let s := start f g p addr
    ∃ t, Run.iter (next p x) s t = some (.eval (final g (word w i) (D.eval x i))) ∧
      Run.peak (next p x) live s t ≤ B ∧ workspace p x s t ≤ 9 * B + 16 := by
  obtain ⟨t, ht, hb⟩ := (run hf hg x hi hs hb).to_iter
  exact ⟨t, ht, hb, Nat.le_trans (workspace_le _ _ _ _) (by omega)⟩

#print axioms used_iff
#print axioms workspace_le
#print axioms next_head
#print axioms evaluate

end CCV.Generator.Boot
