import CCV.HistoryVerifier.Schedule

namespace CCV.HistoryVerifier
open Replay Schedule Prog

theorem log_mono {n m : Nat} (h : n ≤ m) : sizeBits n ≤ sizeBits m := by
  apply (Nat.log2_lt (show n+2 ≠ 0 by omega)).mpr
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_right h 2) Nat.lt_log2_self

namespace Verify

abbrev View (M : Machine) := Fin M.tapes → Symbol M
abbrev Reader (M : Machine) (W : Nat) := Nat → Prog (Entry M W)

variable {M : Machine} {W T b t : Nat} {get : Reader M W} {u : Nat → Entry M W}

def rows (u : Nat → Entry M W) : Nat → Row M := fun t => decode (u t)

def Reads (get : Reader M W) (u : Nat → Entry M W) (T b : Nat) :=
  ∀ t, t ≤ T → (get t).Runs b (u t)

def frame (M : Machine) (W T : Nat) :=
  width (Entry M W) + width (View M) + sizeBits (T+2) + W + 10

/-- One target cell on each tape. A later write to that address overwrites
    the accumulator; no other part of the schedule survives this iteration. -/
def cells (get : Reader M W) (t : Nat) (j : Fin M.tapes → Nat) : Prog (View M) :=
  loop (n := t) (fun _ => M.blank) fun i v =>
  (get i.val).bind fun z =>
  .ret (fun a => (writeAt (decode z) a (j a)).getD (v a))

theorem cells_run (hg : Reads get u T b) (ht : t ≤ T) (j : Fin M.tapes → Nat) :
    (cells get t j).Runs (b + 2*frame M W T) (fun i => cell (rows u) t i (j i)) := by
  let v := fun k i => cell (rows u) k i (j i)
  let B := max b (width (Entry M W) + width (View M))
  unfold cells
  refine Runs.mono (loop_run (b := B) v rfl ?_) ?_
  · intro i
    have hi : v (i.val+1) = fun a => (writeAt (decode (u i.val)) a (j a)).getD (v i.val a) := by
      funext a
      unfold v
      rw [cell, rows]
      cases writeAt (decode (u i.val)) a (j a) <;> rfl
    rw [hi]
    refine Runs.bind (c := width (View M)) (hg i.val (by omega)) ?_
    exact ret_run _
  · have := log_mono (show t+1 ≤ T+2 by omega)
    change sizeBits (t+1) + width (View M) + B ≤ _
    unfold B frame; omega

def input (x : List Bool) (W j : Nat) : Prog Bool where
  Cfg := Scan.Cfg
  start := Scan.start x (word W (j-1))
  step := Scan.step
  cost := Scan.cost
  read
    | .done b => some b
    | _ => none
  usage := Usage.scan

theorem input_run (x : List Bool) (j : Nat) (hj : j < 2^W) :
    (input x W j).Runs W (x[j-1]?.getD false) := by
  have r := Scan.correct_total x (word W (j-1))
  rw [length_word, num_word (by omega : j-1 < 2^W)] at r
  exact ⟨_, r, rfl, rfl⟩

def symbol (n j : Nat) (a : Bool) : InputSymbol :=
  if j = 0 then .left else if j ≤ n then .bit a else .right

theorem symbol_eq (x : List Bool) (j : Nat) :
    symbol x.length j (x[j-1]?.getD false) = readInput x j := by
  cases j with
  | zero => rfl
  | succ j =>
    by_cases h : j < x.length
    · simp [readInput, symbol, List.getElem?_eq_getElem h, show j+1 ≤ x.length from h]
    · simp [readInput, symbol, List.getElem?_eq_none (by omega : x.length ≤ j),
        show ¬ j+1 ≤ x.length by omega]

def compareStep (n : Nat) (r s : Row M) (a : Bool) (v : View M) : Bool :=
  let act := transition M r.state (symbol n r.inputHead a) v
  decide (s.state = act.state) &&
    decide (s.inputHead = moveInput n r.inputHead act.inputMove) &&
    allFin fun i => decide (s.workHead i = moveHead (r.workHead i) (act.workMove i)) &&
      sameWrite (r.write i) (act.write i)

def one (get : Reader M W) (x : List Bool) (t : Nat) : Prog Bool :=
  (get t).bind fun r =>
  (get (t+1)).bind fun s =>
  (input x W (decode r).inputHead).bind fun a =>
  (cells get t (decode r).workHead).bind fun v =>
  .ret (compareStep x.length (decode r) (decode s) a v)

theorem one_run (hg : Reads get u T b) (x : List Bool) (ht : t < T) :
    (one get x t).Runs (b + 5 * frame M W T) (stepCheck x (rows u) t) := by
  let r := decode (u t)
  let s := decode (u (t+1))
  let a := x[r.inputHead-1]?.getD false
  let v := fun i => cell (rows u) t i (r.workHead i)
  have hj : r.inputHead < 2^W := field_lt _ _
  have e : stepCheck x (rows u) t = compareStep x.length r s a v := by
    unfold compareStep a
    rw [symbol_eq]; rfl
  rw [e, one]
  let E := width (Entry M W)
  let F := frame M W T
  let C := max (b + 2*F) (width (View M) + 1)
  let D := max W (1+C)
  refine Runs.mono (b := max b (E + max b (E + D))) ?_ ?_
  · refine Runs.bind (c := max b (E + D)) (hg t (by omega)) ?_
    refine Runs.bind (c := D) (hg (t+1) ht) ?_
    refine Runs.bind (c := C) (input_run x _ hj) ?_
    refine Runs.bind (c := 1) (cells_run hg (Nat.le_of_lt ht) r.workHead) ?_
    exact ret_run _
  · unfold E D C F frame; omega

#print axioms cells_run
#print axioms input_run
#print axioms one_run

end Verify
end CCV.HistoryVerifier
