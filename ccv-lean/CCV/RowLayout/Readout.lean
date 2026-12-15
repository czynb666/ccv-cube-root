import CCV.RowLayout.Budget

namespace CCV.RowLayout
open Sharing Model Lift.Scalar

variable {w n m cap i j p : Nat} {desc ext : List Bool} {gs : List BGate} {s : Store Bool}

def readRows (n : Nat) (u : Grid) (y : Env) (i : Nat) : Series.Row :=
  if i < 11*n then SeriesDag.readLayout (11*n) (y ∘ rowBus n u) i else .minus

def readPorts (n : Nat) (u : Grid) (y : Env) (p : Nat) : Option Nat :=
  if p < 2*n then readPort (Series.rounds (11*n)) (y ∘ portBus n u p) else none

theorem terminal_lt (w m cap : Nat) (hi : i < bands n) (hj : j < pitch n) :
    terminal w n m i j < (circuit w n m cap).size :=
  (collected (field w n) n m cap [] i hi j hj).lt

theorem terminal_safe (w m cap : Nat) (hi : i < bands n) (hj : j < pitch n) :
    terminal w n m i j < (circuit w n m cap).size ∧
    (circuit w n m cap).depth (terminal w n m i j) ≤ latency w n m := by
  have ht := terminal_lt w m cap hi hj
  exact ⟨ht, (resource (field w n) n m cap).2.2 _ ht⟩

theorem flag_lt (w n m cap : Nat) : flag w n m < (circuit w n m cap).size :=
  terminal_lt w m cap (i := 11*n+2*n) (j := 0) (by unfold bands; omega)
    (Nat.lt_of_le_of_lt (Nat.zero_le _) (pitch_bounds n).1)

theorem flag_iff (hw : desc.length = n * Encoding.stride w) (ext : List Bool) (cap : Nat) :
    (circuit w n ext.length cap).eval (desc ++ ext) (flag w n ext.length) = true ↔
      ∃ gs, Encoding.decodeBits w n desc = some gs ∧ Encoding.Inputs ext.length gs ∧
        gs.countP BGate.isCmp ≤ cap ∧ ∃ s, bRun (Encoding.codeInput ext) gs = some s := by
  have he := accept_iff (w := field w n) (n := n) (hw.trans (field_mul w n).symm) ext cap
  rw [field_decode] at he
  exact he

/-- Only two input segments, with the values of both segments free to vary. -/
theorem compiled (cap : Nat) (hd : Encoding.decodeBits w n desc = some gs)
    (hx : Encoding.Inputs ext.length gs) (hr : bRun (Encoding.codeInput ext) gs = some s) :
    let C := circuit w n ext.length cap
    let a := net (Encoding.codeInput ext) gs
    Fields (dagTrace C (desc ++ ext)) (inputEnv (desc ++ ext)) C.size (latency w n ext.length)
      n (terminal w n ext.length) (IntegerValue.program a.rows) a.ports.out :=
  compile_bits cap ((field_decode w n desc).trans hd) hx hr

theorem row_bus (w n m cap : Nat) :
    DivBus (circuit w n m cap) (SeriesDag.layoutBits (11*n)) (latency w n m)
      (rowBus n (terminal w n m)) := by
  intro j hj
  have hn : j < (11*n) * SeriesDag.stride (11*n) := hj
  have hp : 0 < SeriesDag.stride (11*n) := by unfold SeriesDag.stride; omega
  have hi := (Nat.div_lt_iff_lt_mul hp).mpr hn
  rw [rowBus]
  exact terminal_safe w m cap (by unfold bands; omega)
    (Nat.lt_of_lt_of_le (Nat.mod_lt _ hp) (pitch_bounds n).2.2)

theorem port_bus (w m cap : Nat) (hp : p < 2*n) :
    DivBus (circuit w n m cap) (1 + Series.rounds (11*n)) (latency w n m)
      (portBus n (terminal w n m) p) := by
  intro j hj
  rw [portBus]
  exact terminal_safe w m cap (by unfold bands; omega) (Nat.lt_trans hj (pitch_bounds n).2.1)

theorem presence (cap : Nat) (hd : Encoding.decodeBits w n desc = some gs)
    (hx : Encoding.Inputs ext.length gs) (hr : bRun (Encoding.codeInput ext) gs = some s)
    (hp : p < 2*n) :
    (circuit w n ext.length cap).eval (desc ++ ext) (portBus n (terminal w n ext.length) p 0) =
      (s.out p).isSome :=
  (eval_lit ((compiled cap hd hx hr).present hp)).trans (archive hr p).1

theorem Fields.decode {C : Replay.Dag} {xs : List Bool} {u : Grid} {d : Nat} {ρ x : Env}
    (hf : Fields (dagTrace C xs) ρ C.size d n u (IntegerValue.program (net x gs).rows)
      (net x gs).ports.out) (len : gs.length = n) (hr : bRun x gs = some s) :
    readRows n u (C.eval xs) = IntegerValue.program (net x gs).rows ∧
    readPorts n u (C.eval xs) = (net x gs).ports.out ∧
    SeriesDag.Knows (dagTrace C xs) ρ C.size d (11*n) (pins n u) (IntegerValue.program (net x gs).rows) := by
  refine ⟨?_, ?_, hf.knows⟩
  · funext i
    by_cases hi : i < 11*n
    · rw [readRows, ite_eq_left hi]; exact hf.read_layout hi
    · have hb : (net x gs).rows.length ≤ 11*n := by simpa only [len] using row_bound x gs
      rw [readRows, ite_eq_right hi, IntegerValue.program,
        List.getElem?_eq_none (show (net x gs).rows.length ≤ i by omega)]
  · funext p
    by_cases hp : p < 2*n
    · rw [readPorts, ite_eq_left hp]; exact hf.read_port hp
    · rw [readPorts, ite_eq_right hp]
      cases e : (net x gs).ports.out p with
      | none => rfl
      | some r =>
        have h : p < 2*(net x gs).ports.time := (wiring hr).2.2.1.bound p r e
        have ht : (net x gs).ports.time = n := (Lift.compile_time BGate.refs (emit x) gs).trans len
        omega

theorem layout_correct (cap : Nat) (hd : Encoding.decodeBits w n desc = some gs)
    (hx : Encoding.Inputs ext.length gs) (hr : bRun (Encoding.codeInput ext) gs = some s) :
    let C := circuit w n ext.length cap
    let u := terminal w n ext.length
    let y := C.eval (desc ++ ext)
    let a := net (Encoding.codeInput ext) gs
    readRows n u y = IntegerValue.program a.rows ∧ readPorts n u y = a.ports.out ∧
      SeriesDag.Knows (dagTrace C (desc ++ ext)) (inputEnv (desc ++ ext)) C.size
        (latency w n ext.length) (11*n) (pins n u) (IntegerValue.program a.rows) :=
  (compiled cap hd hx hr).decode (Encoding.decodeBits_eq_some_iff.mp hd).1 hr

/-- Semantic consumer of the computed bits. `IntegerValue.answers` is not
    counted as a gate of the layout circuit. -/
def interpret (w n cap : Nat) (desc ext : List Bool) : Option (Nat → Option Bool) :=
  let m := ext.length
  let y := (circuit w n m cap).eval (desc ++ ext)
  let u := terminal w n m
  if desc.length = n * Encoding.stride w ∧ y (flag w n m) = true then
    some (fun p => (readPorts n u y p).map
      (IntegerValue.answers (readRows n u y) (11*n) (BooleanValue.rounds cap)))
  else none

theorem interpret_eq (w n cap : Nat) (desc ext : List Bool) :
    interpret w n cap desc ext = IntegerValue.evaluate w n cap desc ext := by
  have iff' : (desc.length = n * Encoding.stride w ∧
      (circuit w n ext.length cap).eval (desc ++ ext) (flag w n ext.length) = true) ↔
      (Encoding.acceptBits w n ext.length cap desc.length).eval (Encoding.codeInput desc) = true := by
    by_cases hw : desc.length = n * Encoding.stride w
    · rw [and_iff_right hw, flag_iff hw, Encoding.eval_acceptBits _ _ _ _ _ (Encoding.codeInput ext)]
    · simp only [hw, false_and, Encoding.acceptBits, ite_false, Words.Expr.eval, Bool.false_eq_true]
  simp only [interpret, IntegerValue.evaluate, iff']
  split
  next h =>
    obtain ⟨gs, hd, hx, _, s, hr⟩ :=
      (Encoding.eval_acceptBits _ _ _ _ desc (Encoding.codeInput ext)).mp h
    obtain ⟨hrows, hports, _⟩ := layout_correct cap hd hx hr
    rw [hrows, hports, hd, Option.map_some]
    rfl
  · rfl

#print axioms flag_iff
#print axioms compiled
#print axioms row_bus
#print axioms port_bus
#print axioms presence
#print axioms layout_correct
#print axioms interpret_eq

end CCV.RowLayout
