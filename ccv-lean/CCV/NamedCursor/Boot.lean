import CCV.NamedCursor.BootCost

namespace CCV.NamedCursor.Bootstrap
open NamedGraph IndexExpr Replay Generator

variable (a : MuxCursor.Code) (addr : Expr 1) (r : Nat) {z m w n s : Nat}

/-- The driver follows `Boot.next` to termination; no running time or
    externally supplied termination certificate is part of the input. -/
theorem solve_root (target : Bool) (xs : List Bool)
    (hg : (raw m w n s).size ≤ (z+2)^r) (hx : (raw m w n s).inputs ≤ (z+2)^r)
    (spec : ∀ j, j < (raw m w n s).size → a.Spec z j ((raw m w n s).gate j))
    (hi : Roots.request m w n s target < (z+2)^r)
    (ha : addr.eval z (arg (Roots.request m w n s target)) = Roots.address m w n s target) :
    let W := width a addr r z
    Boot.solve addr.pin.gen a.gen (parameter z) xs (word W (Roots.request m w n s target))
      (Boot.accessible (run a addr r target xs hg hx spec hi ha) rfl) =
        some ((net m w n s).eval xs (if target then result m w n s else flag m w n s)) :=
  Boot.solve_eq (run a addr r target xs hg hx spec hi ha)

/-- With the canonical parameter, the request bound and selector equation
    hold for every capacity (including capacities above the row count). -/
theorem run_tape (target : Bool) (xs : List Bool)
    (hg : (raw m w n s).size ≤ (tape m w n+2)^r)
    (spec : ∀ j, j < (raw m w n s).size → a.Spec (tape m w n) j ((raw m w n s).gate j)) :
    let L := tape m w n
    let W := width a Roots.selector (max 5 r) L
    let B := work a Roots.selector (max 5 r) L (limit m w n s)
    let init := Boot.start Roots.selector.pin.gen a.gen (parameter L) (word W (Roots.request m w n s target))
    let v := (net m w n s).eval xs (if target then result m w n s else flag m w n s)
    Run (Boot.next (parameter L) xs) Boot.live B init
      (.eval (final a.gen (word W (Roots.address m w n s target)) v)) := by
  let L := tape m w n
  have hp : 0 < L+2 := Nat.succ_pos _
  have hx : L ≤ (L+2)^max 5 r := Nat.le_trans (Nat.le_add_right ..) (Nat.le_self_pow (by omega) _)
  have hi := Nat.lt_of_lt_of_le (Roots.request_lt m w n s target)
    (Nat.pow_le_pow_right hp (Nat.le_max_left 5 r))
  exact run a Roots.selector (max 5 r) target xs
    (Nat.le_trans hg (Nat.pow_le_pow_right hp (Nat.le_max_right ..))) hx spec hi
    (Roots.selector_eq m w n s target)

theorem evaluate_tape (target : Bool) (xs : List Bool)
    (hg : (raw m w n s).size ≤ (tape m w n+2)^r)
    (spec : ∀ j, j < (raw m w n s).size → a.Spec (tape m w n) j ((raw m w n s).gate j)) :
    let L := tape m w n
    let W := width a Roots.selector (max 5 r) L
    let B := work a Roots.selector (max 5 r) L (limit m w n s)
    let init := Boot.start Roots.selector.pin.gen a.gen (parameter L) (word W (Roots.request m w n s target))
    let v := (net m w n s).eval xs (if target then result m w n s else flag m w n s)
    ∃ t, Run.iter (Boot.next (parameter L) xs) init t =
        some (.eval (final a.gen (word W (Roots.address m w n s target)) v)) ∧
      Run.peak (Boot.next (parameter L) xs) Boot.live init t ≤ B ∧
      Boot.workspace (parameter L) xs init t ≤ 9*B+16 :=
  Registers.workspace (run_tape a r target xs hg spec)

#print axioms startup
#print axioms implements
#print axioms run
#print axioms evaluate
#print axioms solve_root
#print axioms run_tape
#print axioms evaluate_tape
#print axioms work_add
#print axioms work_le_of_bits
#print axioms work_le
#print axioms work_le_tape

end CCV.NamedCursor.Bootstrap
