import CCV.DraftCursor.Base
import CCV.NamedCursor.Last

namespace CCV.DraftCursor
open Replay Sharing TreeCursor IndexExpr Registers

def literal (l : Nat) : Words.Expr :=
  if l < 2 then .lit (decide (l = 1))
  else if l%2 < 1 then .not (.var ((l-2)/2)) else .var ((l-2)/2)

theorem literal_eval (x : Nat → Bool) (l : Nat) :
    (literal l).eval x = true ↔ Holds x l := by
  unfold literal Holds
  split
  · simp [Words.Expr.eval]
  · split
    · rw [decide_eq_false (show l%2 ≠ 1 by omega)]
      simp [Words.Expr.eval]
    · rw [decide_eq_true (show l%2 = 1 by omega)]
      rfl

theorem literal_depth (l : Nat) : (literal l).depth ≤ 1 := by
  unfold literal
  split
  · exact Nat.zero_le _
  · split <;> simp [Words.Expr.depth]

def literalCode {v : Nat} (cut l : Expr v) : Twig.Code v :=
  let i := (l-2)/2
  let var := Twig.clipped cut i i
  fun c b j => .branch l 2 (Twig.bit l c b j)
    (.branch (l%2) 1 (Twig.fork .nand var var c b j) (var c b j))

theorem literal_tracks {v z : Nat} {x : Bank v} (cut l : Expr v) :
    Twig.Tracks z x id (Encoding.Circuit.clip (cut.eval z x) (literal (l.eval z x)))
      (literalCode cut l) := by
  let i := (l-2)/2
  let var := Twig.clipped cut i i
  have hv : Twig.Tracks z x id (Encoding.Circuit.clip (cut.eval z x) (.var (i.eval z x))) var :=
    Twig.tracks_clipped cut i i rfl
  intro c b j h hc
  rw [literalCode, GateExpr.eval, literal, show (2 : Expr v).eval z x = 2 from rfl]
  by_cases hl : l.eval z x < 2
  · rw [ite_eq_left hl, ite_eq_left hl, Encoding.Circuit.clip]
    have he : l.eval z x = (decide (l.eval z x = 1)).toNat := by
      rcases show l.eval z x = 0 ∨ l.eval z x = 1 by omega with he|he <;> rw [he] <;> rfl
    exact Twig.tracks_bit l he c b j hc
  rw [ite_eq_right hl, ite_eq_right hl, GateExpr.eval,
    show (l%2).eval z x = l.eval z x % 2 from rfl, show (1 : Expr v).eval z x = 1 from rfl]
  by_cases hs : l.eval z x % 2 < 1
  · rw [ite_eq_left hs, ite_eq_left hs, Encoding.Circuit.clip]
    exact Twig.Tracks.fork (e := .not (Encoding.Circuit.clip (cut.eval z x) (.var (i.eval z x))))
      (op := .nand) rfl hv hv c b j hc
  · rw [ite_eq_right hs, ite_eq_right hs]
    exact hv c b j hc

/-- A bank of parallel reductions. Even a short lane reserves a whole tree;
    thus addressing uses arithmetic on the dimensions, not the tape. -/
structure Band where
  conj : Bool
  inputs : Nat
  count : Nat
  len : Nat
  entry : Nat → Nat → Nat

namespace Band
variable (B : Band)

def height := B.len.log2 + 2
def cells := slots B.height
def term (p k : Nat) := literal (B.entry p k)
def signal (p : Nat) := Fold.tree B.conj B.len (B.term p)
def bus := List.ofFn fun p : Fin B.count => B.signal p.val
def net := Encoding.Circuit.dag B.inputs B.height B.bus
def pin := Encoding.Circuit.address B.inputs B.height

theorem size : B.net.size = B.inputs + B.count * B.cells := by
  rw [net, Encoding.Circuit.dag_size, bus, List.length_ofFn]; rfl

theorem input_gate {i : Nat} (hi : i < B.inputs) : B.net.gate i = .inp i :=
  extend_gate_old (inputsDag B.inputs) (Encoding.Circuit.build B.inputs B.height B.bus B.inputs) hi

theorem input_spec (xs : List Bool) {i : Nat} (hi : i < B.inputs) :
    i < B.net.size ∧ B.net.depth i = 0 ∧ B.net.eval xs i = Encoding.codeInput xs i := by
  have h : i < B.net.size := by rw [B.size]; exact Nat.lt_of_lt_of_le hi (Nat.le_add_right ..)
  exact ⟨h, B.net.depth_inp h (B.input_gate hi), B.net.eval_inp xs h (B.input_gate hi)⟩

theorem shallow : ∀ e ∈ B.bus, e.depth ≤ B.height := by
  intro e he
  obtain ⟨p,rfl⟩ := List.mem_ofFn.mp he
  have h : ∀ i, i < B.len → (B.term p.val i).depth ≤ 1 := fun _ _ => literal_depth _
  have le : 1 + (B.len.log2 + 1) ≤ B.height := by unfold height; omega
  rw [signal, Fold.tree]
  split
  · exact Nat.le_trans (Encoding.depth_allTree h) le
  · exact Nat.le_trans (Encoding.depth_anyTree h) le

theorem output {xs : List Bool} {p : Nat} (hx : xs.length ≤ B.inputs) (hp : p < B.count) :
    B.pin p < B.net.size ∧ B.net.depth (B.pin p) ≤ B.height + 1 ∧
      B.net.eval xs (B.pin p) = (B.signal p).eval (Encoding.codeInput xs) :=
  Encoding.Circuit.output_spec B.shallow (by simp [bus,hp]) hx

theorem slot_gate {p j : Nat} (hp : p < B.count) (hj : j < B.cells) :
    let b := B.inputs + p * B.cells
    B.net.gate (b+j) = slot id B.height (Encoding.Circuit.clip B.inputs (B.signal p)) b j := by
  let t := Encoding.Circuit.build B.inputs B.height B.bus B.inputs
  have hs : Safe B.inputs t := (Encoding.Circuit.build_spec B.shallow B.inputs []).1
  have hsize : p * B.cells + j < t.size := by
    change p * B.cells + j < B.bus.length * B.cells
    rw [bus, List.length_ofFn]
    exact lane_bound hp hj
  have lookup : B.bus[p]? = some (B.signal p) := by simp [bus, hp]
  have ht := (extend_exact_iff (inputsDag B.inputs) t).mpr hs _ hsize
  change B.net.gate (B.inputs + (p*B.cells+j)) =
    slot id B.height (Encoding.Circuit.bus B.inputs B.bus ((p*B.cells+j)/B.cells))
      (B.inputs + ((p*B.cells+j)/B.cells)*B.cells) ((p*B.cells+j)%B.cells) at ht
  rw [← Nat.add_assoc, (lane_unpack p hj).1, (lane_unpack p hj).2, Encoding.Circuit.bus, lookup] at ht
  exact ht

#print axioms literal_tracks
#print axioms output
#print axioms slot_gate

end Band
end CCV.DraftCursor
