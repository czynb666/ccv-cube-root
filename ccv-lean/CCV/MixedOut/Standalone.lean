import CCV.MixedOut.Build
import CCV.MixedOut.Read
import CCV.MixedOut.Bounds
import CCV.MixedInput.Front

namespace CCV.MixedOut.Standalone

open MixedSchedule Sharing
open MixedInput (inputs frontB cost latency)
open Encoding.Extra.Mixed (Data execute)

variable {m P n a : Nat} {b : Data m P n} {f : Tape P n} {v : Trace}

/-- The first input segment is the original description. The final tape
    is a second segment of variable bits, omitted for the empty instance. -/
def suffix (P n : Nat) := if P = 0 then 0 else coords P n * width P n
def arity (m P n : Nat) := inputs m P n + suffix P n
def pins (b : Data m P n) (f : Tape P n) := List.ofFn b.bits ++ if P = 0 then [] else List.ofFn f
def cables (m P n : Nat) : Bus := fun k => inputs m P n + k

theorem pins_length (b : Data m P n) (f : Tape P n) : (pins b f).length = arity m P n := by
  rw [pins, List.length_append, Bounds.input_length, arity, suffix]
  split <;> simp

private theorem program_wires (h : Rep v (inputEnv (pins b f)) (arity m P n) 0
    (arity m P n) id Words.Expr.var) :
    Rep v b.env (arity m P n) 0 (inputs m P n) id Words.Expr.var := by
  intro j hj
  have he := h j (Nat.lt_of_lt_of_le hj (Nat.le_add_right _ _))
  refine ⟨he.lt,he.eval.trans ?_,he.depth⟩
  have hl : j < (List.ofFn b.bits).length := by rw [Bounds.input_length]; exact hj
  rw [Words.Expr.eval, Words.Expr.eval, ← MixedInput.input_eq, pins, inputEnv, inputEnv,
    List.getElem?_append_left hl]

private theorem tape_wires (hp : P ≠ 0) (h : Rep v (inputEnv (pins b f)) (arity m P n) 0
    (arity m P n) id Words.Expr.var) :
    Route.TapeWires v b.env (arity m P n) 0 f (cables m P n) := by
  intro k
  have hl : inputs m P n + k.val < arity m P n := by
    rw [arity, suffix, ite_eq_right hp]; exact Nat.add_lt_add_left k.isLt _
  have hk := h _ hl
  refine ⟨hk.lt,hk.eval.trans ?_,hk.depth⟩
  rw [Words.Expr.eval, Words.Expr.eval, pins, ite_eq_right hp, inputEnv,
    List.getElem?_append_right (by rw [Bounds.input_length]; omega), Bounds.input_length,
    Nat.add_sub_cancel_left]
  simp [k.isLt]

def body (m P a : Nat) : Build (Archive (a+1)) :=
  seqB (frontB m P (a+1) id) fun y => outputB P a y (cables m P (a+1))

def graph (m P a : Nat) := fromInputs (arity m P (a+1)) (body m P a)
def ports (m P a : Nat) := (body m P a (arity m P (a+1))).out
def gates (m P n : Nat) := cost m P n + totalN P n
def delay (m P n : Nat) := latency m P n + totalD P n

variable {b : Data m P (a+1)} {f : Tape P (a+1)}

theorem body_spec (h : Rep v (inputEnv (pins b f)) (arity m P (a+1)) 0
    (arity m P (a+1)) id Words.Expr.var) :
    Spec v (arity m P (a+1)) (body m P a) (gates m P (a+1))
      (ArchiveWires v b.env (arity m P (a+1) + gates m P (a+1)) (delay m P (a+1)) P
        (MixedInput.ok b) (atTape b f)) := by
  rw [body, gates, delay, ← Nat.add_assoc (arity m P (a+1))]
  have hfront := MixedInput.front_spec (b := b) (program_wires h)
  rw [Nat.zero_add] at hfront
  refine Spec.seq hfront ?_
  intro y hy
  by_cases hp : P = 0
  · subst P
    rw [totalN_zero, totalD_zero]
    exact empty_spec hy _ _
  · exact output_spec hy ((tape_wires hp h).mono (Nat.le_add_right ..) (Nat.zero_le _))

theorem graph_spec (b : Data m P (a+1)) (f : Tape P (a+1)) :
    let D := graph m P a
    let z := arity m P (a+1)
    D.size = z + gates m P (a+1) ∧ Safe z (body m P a z) ∧
      (∀ i, i < gates m P (a+1) → D.gate (z+i) = (body m P a z).gate i) ∧
      ArchiveWires (dagTrace D (pins b f)) b.env D.size (delay m P (a+1)) P
        (MixedInput.ok b) (atTape b f) (ports m P a) := by
  intro D z
  have h := body_spec (b := b) (f := f) (inputs_rep z (body m P a) (pins b f))
  obtain ⟨hs,hw,he,hr⟩ := compile_spec (d := inputsDag z) (p := body m P a) (x := pins b f) h
  change D.size = z + gates m P (a+1) at hs
  refine ⟨hs,hw,he,?_⟩
  rw [hs]
  exact hr

#print axioms pins_length
#print axioms body_spec
#print axioms graph_spec

end CCV.MixedOut.Standalone
