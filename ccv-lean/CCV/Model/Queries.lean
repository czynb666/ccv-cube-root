import CCV.Model.BoolEmbed
import CCV.Model.Checking
import CCV.Model.Equations

namespace CCV.Model

variable {N : Nat} {α : Type}

theorem bit_comparison (b c : Bool) : (b && c, b || c) = (min b c, max b c) := by
  cases b <;> cases c <;> decide

/-- Queries have no effect on the store. In particular `ps` need not be nodup. -/
def Store.observe (s : Store α) (ps : List Nat) : Option (List α) := ps.mapM s.out

theorem Store.observe_iff (s : Store α) (ps : List Nat) :
    (s.observe ps).isSome ↔ ∀ p ∈ ps, ∃ a, s.out p = some a := by
  unfold observe
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [List.mapM_cons]
    cases hp : s.out p <;> simp [hp, ← ih]
    cases ps.mapM s.out <;> rfl

/-- A static request check. `P` counts records and `c` counts Boolean comparisons.
Taking `c = P` leaves no extra comparison limit on a mixed network. -/
def accepts (P c : Nat) (gs : List (Gate N)) (ps : List Nat) : Bool :=
  decide (gs.length ≤ P) && decide (gs.countP Gate.isCmp ≤ c) &&
    ((check gs).bind (fun s => s.observe ps)).isSome

theorem accepts_iff (x : Nat → Bool) (P c : Nat) (gs : List (Gate N)) (ps : List Nat) :
    accepts P c gs ps = true ↔ gs.length ≤ P ∧ gs.countP Gate.isCmp ≤ c ∧
      ∃ s, run x gs = some s ∧ (s.observe ps).isSome := by
  unfold accepts
  rw [check_eq_map_run x]
  cases h : run x gs with
  | none => simp
  | some s =>
    have he : (s.kinds.observe ps).isSome = (s.observe ps).isSome := by
      apply Bool.eq_iff_iff.mpr
      rw [Store.observe_iff, Store.observe_iff]
      simp only [Store.kinds, ← Option.isSome_iff_exists, Option.isSome_map]
    simp [he, and_assoc]

def bAccepts (P c : Nat) (gs : List BGate) (ps : List Nat) : Bool :=
  accepts P c (gs.map (BGate.embed 3)) ps

theorem bAccepts_iff (x : Nat → Bool) (P c : Nat) (gs : List BGate) (ps : List Nat) :
    bAccepts P c gs ps = true ↔ gs.length ≤ P ∧ gs.countP BGate.isCmp ≤ c ∧
      ∃ s, bRun x gs = some s ∧ (s.observe ps).isSome := by
  rw [bAccepts, accepts_iff x, List.length_map, countP_embed, run_embed]
  cases h : bRun x gs with
  | none => simp
  | some s =>
    have he : ((s.embed 3).observe ps).isSome = (s.observe ps).isSome := by
      apply Bool.eq_iff_iff.mpr
      rw [Store.observe_iff, Store.observe_iff]
      simp only [Store.embed_out, ← Option.isSome_iff_exists, Option.isSome_map]
    simp [he]

theorem wellTyped_iff_equations (x : Nat → Bool) (gs : List (Gate N)) :
    WellTyped gs ↔ ∃ v, (mixed N x).Equations gs v := by
  rw [wellTyped_iff_run x]
  constructor
  · rintro ⟨s, h⟩
    exact ⟨s.out, (run_iff_trace.mp h).equations⟩
  · rintro ⟨v, h⟩
    obtain ⟨s, ht, _⟩ := h.reconstruct
    exact ⟨s, run_iff_trace.mpr ht⟩

theorem bWellTyped_iff (N : Nat) (x : Nat → Bool) (gs : List BGate) :
    WellTyped (gs.map (BGate.embed N)) ↔ ∃ s, bRun x gs = some s := by
  rw [wellTyped_iff_run x, run_embed, ← Option.isSome_iff_exists,
    Option.isSome_map, Option.isSome_iff_exists]

theorem bReject_iff (N : Nat) (x : Nat → Bool) (gs : List BGate) :
    reject (gs.map (BGate.embed N)) = true ↔ bRun x gs = none := by
  rw [reject_iff_run_none x, run_embed_none_iff]

theorem bRun_none_iff_run_none (x y : Nat → Bool) (gs : List BGate) :
    bRun x gs = none ↔ bRun y gs = none := by
  rw [← bReject_iff 3 x, bReject_iff 3 y]

example : bAccepts 3 1 [.input 0, .input 0, .cmp 0 2] [0, 4, 0, 5] = true := by decide
example : bAccepts 3 0 [.input 0, .input 0, .cmp 0 2] [0] = false := by decide
example : bAccepts 2 1 [.input 0, .input 0, .cmp 0 2] [0] = false := by decide
example : bAccepts 2 0 [.input 0, .drop 0] [1] = false := by decide
example : bAccepts 2 0 [.input 0, .drop 0] [0, 0] = true := by decide

#print axioms bit_comparison
#print axioms accepts_iff
#print axioms bAccepts_iff
#print axioms wellTyped_iff_equations
#print axioms bWellTyped_iff
#print axioms bReject_iff

end CCV.Model
