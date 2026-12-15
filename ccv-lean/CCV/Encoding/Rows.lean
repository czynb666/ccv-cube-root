import CCV.Encoding.Dispatch
import CCV.Encoding.Legal

namespace CCV.Encoding

open Model Words

variable {w n m i j p : Nat} {ρ : Nat → Bool} {gs : List BGate} {g : BGate}

theorem parsed_of_legal (hd : decodeNet w n ρ = some gs) (ha : Inputs m gs) (hl : Legal gs) :
    Parsed w n m ρ gs := by
  refine ⟨hd, fun i g e => ⟨?_, ?_⟩⟩
  · rintro a rfl
    exact ha i a e
  · intro p hp
    have := hl.ref_lt e hp
    have := row_lt hd e
    omega

def earlier (w n m i : Nat) (f : Nat → BGate → Bool) : Expr :=
  anyTree i fun j => atRow w n m j fun g => .lit (f j g)

theorem Parsed.eval_earlier (a : Parsed w n m ρ gs) (hi : i ≤ n) (f : Nat → BGate → Bool) :
    (earlier w n m i f).eval ρ = true ↔
      ∃ j g, gs[j]? = some g ∧ j < i ∧ f j g = true := by
  rw [earlier, eval_anyTree]
  constructor
  · rintro ⟨j, hj, h⟩
    have he := List.getElem?_eq_getElem (l := gs) (show j < gs.length by rw [a.length]; omega)
    rw [a.eval_atRow he, Expr.eval] at h
    exact ⟨j, _, he, hj, h⟩
  · rintro ⟨j, g, he, hj, h⟩
    exact ⟨j, hj, by rw [a.eval_atRow he, Expr.eval, h]⟩

instance (j : Nat) (g : BGate) (p : Nat) : Decidable (Produces j g p) := by
  cases g <;> simp only [Produces] <;> infer_instance

def available (w n m i p : Nat) : Expr :=
  .and (earlier w n m i fun j g => decide (Produces j g p))
    (.not (earlier w n m i fun _ g => decide (p ∈ g.refs)))

def Available (gs : List BGate) (i p : Nat) : Prop :=
  (∃ j h, gs[j]? = some h ∧ j < i ∧ Produces j h p) ∧
  ¬ ∃ j h, gs[j]? = some h ∧ j < i ∧ p ∈ h.refs

theorem Parsed.eval_available (a : Parsed w n m ρ gs) (hi : i ≤ n) (p : Nat) :
    (available w n m i p).eval ρ = true ↔ Available gs i p := by
  simp only [available, Expr.eval, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
    a.eval_earlier hi, decide_eq_true_eq, Available]

def onRefs (g : BGate) (f : Nat → Expr) : Expr :=
  match g with
  | .pad | .input _ | .const _ => .lit true
  | .drop p | .copy p | .neg p => f p
  | .cmp p q => .and (f p) (f q)

theorem eval_onRefs (ρ : Nat → Bool) (g : BGate) (f : Nat → Expr) :
    (onRefs g f).eval ρ = true ↔ ∀ p ∈ g.refs, (f p).eval ρ = true := by
  cases g <;> simp [onRefs, BGate.refs, Expr.eval]

def localTest (w n m i : Nat) (g : BGate) : Expr :=
  .and (.lit (decide g.refs.Nodup)) (onRefs g (available w n m i))

def rowTest (w n m i : Nat) : Expr := atRow w n m i (localTest w n m i)

def checkRows (w n m : Nat) : Expr := allTree n (rowTest w n m)

theorem Parsed.eval_rowTest (a : Parsed w n m ρ gs) (e : gs[i]? = some g) :
    (rowTest w n m i).eval ρ = true ↔ g.refs.Nodup ∧ ∀ p ∈ g.refs, Available gs i p := by
  have hi := Nat.le_of_lt (row_lt a.decoded e)
  rw [rowTest, a.eval_atRow e]
  simp only [localTest, Expr.eval, Bool.and_eq_true, decide_eq_true_eq, eval_onRefs,
    a.eval_available hi]

theorem Parsed.eval_checkRows (a : Parsed w n m ρ gs) :
    (checkRows w n m).eval ρ = true ↔ Legal gs := by
  rw [checkRows, eval_allTree]
  constructor
  · intro h
    have ok (i : Nat) (g : BGate) (e : gs[i]? = some g) :=
      (a.eval_rowTest e).mp (h i (row_lt a.decoded e))
    refine ⟨fun i g e => ⟨(ok i g e).1, fun p hp => ((ok i g e).2 p hp).1⟩, ?_⟩
    intro i k g f ei ek hik p hp hq
    exact ((ok k f ek).2 p hq).2 ⟨i, g, ei, hik, hp⟩
  · intro l i hi
    have e := List.getElem?_eq_getElem (l := gs) (show i < gs.length by rwa [a.length])
    obtain ⟨dist, prod⟩ := l.1 _ _ e
    refine (a.eval_rowTest e).mpr ⟨dist, fun p hp => ⟨prod p hp, ?_⟩⟩
    rintro ⟨j, g, ej, hj, hq⟩
    exact l.2 j i _ _ ej e hj p hq hp

theorem eval_checkRows (ρ : Nat → Bool) (w n m : Nat) :
    (checkRows w n m).eval ρ = true ↔
      ∃ gs, decodeNet w n ρ = some gs ∧ Inputs m gs ∧ Legal gs := by
  constructor
  · intro h
    obtain ⟨gs, a⟩ := parsed_of_rows (w := w) (n := n) (m := m) (ρ := ρ)
      (f := localTest w n m) ((eval_allTree ρ n (rowTest w n m)).mp h)
    exact ⟨gs, a.decoded, a.inputs, a.eval_checkRows.mp h⟩
  · rintro ⟨gs, hd, ha, hl⟩
    exact (parsed_of_legal hd ha hl).eval_checkRows.mpr hl

#print axioms Parsed.eval_rowTest
#print axioms eval_checkRows

end CCV.Encoding
