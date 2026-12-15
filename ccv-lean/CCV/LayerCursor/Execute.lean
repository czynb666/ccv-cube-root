import CCV.LayerCursor.Machine
import CCV.Generator.Drive

namespace CCV.LayerCursor.Machine
open IndexExpr MuxCursor Replay SeriesDag Generator

def start (S : Shape) (a : Code) (z : Nat) (q : Port) :=
  Boot.start (root S).gen (gates S a) (parameter z) (word (width S a z) (Address.request q))

def work (S : Shape) (a : Code) (z d : Nat) := shortCost S a * sizeBits z + 4*d

variable {S : Shape} {a : Code} {z w n m cap : Nat} {q : Port}

theorem depth_bound {i : Nat} (hi : i < (BooleanGraph.net w n m cap).size) :
    (BooleanGraph.net w n m cap).depth i ≤ Encoded.depthBound w n m cap :=
  BooleanGraph.bounded_depth (Encoded.graph w n m cap) (d := Encoded.depthBound w n m cap) hi

/-- A fixed two-phase machine. The root word appears only at the end;
    its initial state contains the user request and the size tape. -/
theorem run (h : Represents S z w n m cap) (hs : Source S a z) (xs : List Bool) (hq : q.Valid n) :
    let i := Readout.pin w n m cap q
    Run (Boot.next (parameter z) xs) Boot.live (work S a z (Encoded.depthBound w n m cap))
      (start S a z q) (.eval (final (gates S a) (word (width S a z) i)
        ((BooleanGraph.net w n m cap).eval xs i))) := by
  have hi := (Readout.visible w m cap hq).1
  refine Boot.run (address a h hq) (layered h hs) xs hi ?_ ?_
  · exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_max_left ..)) (Nat.le_add_right _ _)
  · apply Nat.add_le_add _ (Nat.mul_le_mul_left _ (depth_bound hi))
    unfold width
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (Nat.le_max_right ..)

/-- The accessibility argument is erased. Execution only follows the
    transition table; no natural-valued iteration bound is passed to it. -/
def read (h : Represents S z w n m cap) (hs : Source S a z) (xs : List Bool) (hq : q.Valid n) :=
  Boot.solve (root S).gen (gates S a) (parameter z) xs (word (width S a z) (Address.request q))
    (Boot.accessible (run h hs xs hq) rfl)

theorem read_eq (h : Represents S z w n m cap) (hs : Source S a z) (xs : List Bool) (hq : q.Valid n) :
    read h hs xs hq = some ((BooleanGraph.net w n m cap).eval xs (Readout.pin w n m cap q)) :=
  Boot.solve_eq (run h hs xs hq)

theorem read_original (h : Represents S z w n m cap) (hs : Source S a z) (xs : List Bool)
    (hq : q.Valid n) : read h hs xs hq =
      some ((Encoded.graph w n m cap).eval xs (q.address w n m cap)) := by
  rw [read_eq, (Readout.visible w m cap hq).2]

private def legal (n : Nat) (q : Port) : Decidable (q.Valid n) := by
  cases q <;> simp only [Port.Valid] <;> infer_instance

/-- A function of the request, not an array stored in a configuration. -/
def bits (h : Represents S z w n m cap) (hs : Source S a z) (xs : List Bool) (q : Port) : Bool :=
  letI := legal n q
  if hq : q.Valid n then (read h hs xs hq).getD false else false

theorem reads (h : Represents S z w n m cap) (hs : Source S a z) (xs : List Bool) :
    Readout.Reads w n m cap xs (bits h hs xs) := by
  intro q hq
  unfold bits
  rw [dite_eq_left hq, read_eq]
  rfl

theorem execution (h : Represents S z w n m cap) (hs : Source S a z) (xs : List Bool)
    (hq : q.Valid n) :
    let u := Readout.pin w n m cap q
    let init := start S a z q
    let B := work S a z (Encoded.depthBound w n m cap)
    ∃ t, Run.iter (Boot.next (parameter z) xs) init t =
        some (.eval (final (gates S a) (word (width S a z) u) (bits h hs xs q))) ∧
      Run.peak (Boot.next (parameter z) xs) Boot.live init t ≤ B ∧
      Boot.workspace (parameter z) xs init t ≤ 9*B+16 := by
  rw [reads h hs xs q hq]
  exact Registers.workspace (run h hs xs hq)

variable {desc ext : List Bool}

def solve (h : Represents S z w n ext.length cap) (hs : Source S a z) (desc : List Bool) :=
  Readout.decode w n desc.length (bits h hs (desc ++ ext))

theorem solve_eq (h : Represents S z w n ext.length cap) (hs : Source S a z) (desc : List Bool) :
    solve h hs desc = Encoded.read w n cap desc ext :=
  (Readout.decode_eq (reads h hs (desc ++ ext))).trans (BooleanGraph.solve_eq ..)

#print axioms run
#print axioms read_eq
#print axioms read_original
#print axioms reads
#print axioms execution
#print axioms solve_eq

end CCV.LayerCursor.Machine
