import CCV.MixedOut.JoinedBudget

namespace CCV.MixedOut.Joined

open MixedSchedule Sharing
open MixedInput (inputs)
open Encoding.Extra.Mixed (Data size)

variable {m P a p : Nat} (hn : 3 ≤ a+1) (q : Loop.Pass)

def solve (m P : Nat) (xs : List Bool) :=
  if xs.length = inputs m P (a+1) then
    (outlets hn q m P).raw.result P ((layered hn q m P).eval xs)
  else none

/-- Only the public length and requested address are tested externally.
    The selected bit already includes the acceptance AND gate. -/
def read (m P p : Nat) (xs : List Bool) (u : Model.Val (a+1)) :=
  if xs.length = inputs m P (a+1) ∧ p < 2*P then
    (layered hn q m P).eval xs ((outlets hn q m P).line p u)
  else false

private theorem dag_value (D : Replay.Dag) (xs : List Bool) : D.eval xs = (dagTrace D xs).val := rfl

theorem solve_eq (hq : P ≠ 0 → Loop.Implements hn q m P) (xs : List Bool) :
    solve hn q m P xs = MixedSchedule.evaluate m P (a+1) xs := by
  rw [solve, MixedSchedule.evaluate, evaluateWith]
  cases hx : Encoding.Extra.Tape.fromList m (size m P (a+1)) ((a+1+5)*P) xs with
  | none =>
    have hl : xs.length ≠ inputs m P (a+1) := Encoding.Extra.Tape.fromList_none.mp hx
    rw [ite_eq_right hl]; rfl
  | some b =>
    rw [Encoding.Extra.Tape.fromList_iff.mp hx, ite_eq_left (Bounds.input_length b),
      Option.bind_some, answersWith_eq (default_certified ..), dag_value]
    exact (layered_spec hn q hq b).raw.read

theorem line_eq (hq : P ≠ 0 → Loop.Implements hn q m P) (b : Data m P (a+1))
    (hp : p < 2*P) (u : Model.Val (a+1)) :
    (layered hn q m P).eval (List.ofFn b.bits) ((outlets hn q m P).line p u) =
      (Loop.line hn q m P p u).eval ((Loop.graph hn q m P).eval (List.ofFn b.bits)) := by
  have hw := (layered_spec hn q hq b).line p hp u
  rw [dag_value (layered hn q m P), hw.eval, Words.Expr.eval]
  exact Bool.eq_iff_iff.mpr ((answer_iff b p u).trans (Loop.line_spec hn q (hq (by omega)) b hp u).symm)

theorem read_eq (hq : P ≠ 0 → Loop.Implements hn q m P) (xs : List Bool) (p : Nat)
    (u : Model.Val (a+1)) : read hn q m P p xs u = Loop.read hn q m P p xs u := by
  rw [read, Loop.read]
  split
  next h =>
    have hx : Encoding.Extra.Tape.fromList m (size m P (a+1)) ((a+1+5)*P) xs ≠ none :=
      fun e => (Encoding.Extra.Tape.fromList_none.mp e) h.1
    obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp (Option.ne_none_iff_isSome.mp hx)
    rw [Encoding.Extra.Tape.fromList_iff.mp hb]
    exact line_eq hn q hq b h.2 u
  next => rfl

theorem answerBit_eq (hq : P ≠ 0 → Loop.Implements hn q m P) {t : Tick P (a+1)}
    (ht : Certified (a+1) t) (xs : List Bool) (p : Nat) (u : Model.Val (a+1)) :
    read hn q m P p xs u = answerBit m P (a+1) t xs p u := by
  rw [read_eq hn q hq]
  apply Bool.eq_iff_iff.mpr
  by_cases h : P = 0
  · subst P
    rw [answerBit_iff ht]
    simp only [Loop.read, Nat.mul_zero, Nat.not_lt_zero, and_false, ite_false, Bool.false_eq_true,
      false_iff]
    rintro ⟨b,ds,s,_,_,_,hs,ho⟩
    have hb := (Model.run_linear hs).2.2.2.bound _ _ ho
    rw [(Model.run_linear hs).1, List.length_ofFn] at hb
    omega
  rw [Loop.read_iff hn q (hq h), answerBit_iff ht]
  simp only [and_iff_right hn]

#print axioms solve_eq
#print axioms line_eq
#print axioms read_eq
#print axioms answerBit_eq

end CCV.MixedOut.Joined
