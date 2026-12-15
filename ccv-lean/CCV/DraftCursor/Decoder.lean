import CCV.DraftCursor.Band

namespace CCV.DraftCursor
open Sharing Replay TreeCursor Encoding NamedGraph

def tapeOf (len : Nat) (f : Nat → Bool) : List Bool := List.ofFn fun i : Fin len => f i.val

@[simp] theorem tapeOf_length (len : Nat) (f : Nat → Bool) : (tapeOf len f).length = len :=
  List.length_ofFn

theorem tapeOf_bit {len i : Nat} (f : Nat → Bool) (hi : i < len) :
    codeInput (tapeOf len f) i = f i := by simp [codeInput, tapeOf, hi]

structure Decoder where
  matrix : Matrix
  m : Nat
  n : Nat
  inputs : Nat
  count : Nat

def delay (m : Nat) := ((width m + width m + 2).log2 + 2 + 1) + 1 + ((m*m).log2 + 2 + 1)

namespace Decoder
variable (D : Decoder)

def inner : Band :=
  let s := D.m * D.m
  ⟨true, D.inputs, D.count * s, width D.m + width D.m + 2,
    fun p k => D.matrix D.m D.n (p/s) (p%s) k⟩

def outer : Band :=
  let s := D.m * D.m
  ⟨false, D.count * s, D.count, s, fun p a => test (p*s+a) true⟩

def net := splice D.inner.net D.outer.net D.inner.pin
def pin (p : Nat) := D.inner.net.size + D.outer.pin p

theorem inputs_eq : D.net.inputs = D.inputs := rfl

theorem input_spec (xs : List Bool) {i : Nat} (hi : i < D.inputs) :
    i < D.net.size ∧ D.net.depth i = 0 ∧ D.net.eval xs i = codeInput xs i := by
  obtain ⟨hlt, hd, hv⟩ := D.inner.input_spec xs hi
  unfold net
  rw [old_eval _ _ _ hlt, old_depth _ _ hlt]
  exact ⟨Nat.lt_of_lt_of_le hlt (Nat.le_add_right ..), hd, hv⟩

theorem wire_lt (j : Nat) (hj : j < D.outer.net.inputs) : D.inner.pin j < D.inner.net.size :=
  (D.inner.output (xs := []) (Nat.zero_le _) hj).1

def results (xs : List Bool) := tapeOf D.inner.count (fun p => (D.inner.signal p).eval (codeInput xs))

theorem results_iff (xs : List Bool) {p a : Nat} (hp : p < D.count) (ha : a < D.m*D.m) :
    codeInput (D.results xs) (p*(D.m*D.m)+a) = true ↔
      ∀ k, k < width D.m + width D.m + 2 → Holds (codeInput xs) (D.matrix D.m D.n p a k) := by
  rw [results, tapeOf_bit _ (show p*(D.m*D.m)+a < D.inner.count from lane_bound hp ha)]
  change (allTree D.inner.len (D.inner.term (p*(D.m*D.m)+a))).eval (codeInput xs) = true ↔ _
  rw [eval_allTree]
  simp only [Band.term, inner, (lane_unpack p ha).1, (lane_unpack p ha).2, literal_eval]

theorem output_iff (xs : List Bool) {p : Nat} (hp : p < D.count) :
    (D.outer.signal p).eval (codeInput (D.results xs)) = true ↔
      Truth D.matrix D.m D.n (codeInput xs) p := by
  change (anyTree (D.m*D.m) (D.outer.term p)).eval _ = true ↔ _
  rw [eval_anyTree, Truth]
  apply exists_congr
  intro a
  apply and_congr_right
  intro ha
  rw [Band.term, literal_eval]
  change Holds _ (test (p*(D.m*D.m)+a) true) ↔ _
  rw [holds_test]
  exact D.results_iff xs hp ha

theorem output {xs : List Bool} {p : Nat} (hx : xs.length ≤ D.inputs) (hp : p < D.count) :
    D.pin p < D.net.size ∧ D.net.depth (D.pin p) ≤ delay D.m ∧
      (D.net.eval xs (D.pin p) = true ↔ Truth D.matrix D.m D.n (codeInput xs) p) := by
  have hy : (D.results xs).length ≤ D.outer.inputs := by rw [results, tapeOf_length]; exact Nat.le_refl _
  obtain ⟨hl, hd, he⟩ := D.outer.output hy hp
  have hs := splice_spec (a := D.inner.net) (b := D.outer.net) (pins := D.inner.pin)
    (k := D.inner.height + 1) xs (D.results xs) (by
      intro j hj
      obtain ⟨lt,dep,val⟩ := D.inner.output hx hj
      refine ⟨lt,dep,val.trans ?_⟩
      exact (tapeOf_bit (len := D.inner.count) (fun i => (D.inner.signal i).eval (codeInput xs)) hj).symm) hl
  refine ⟨Nat.add_lt_add_left hl D.inner.net.size,
    Nat.le_trans hs.1 (Nat.add_le_add_left hd _), ?_⟩
  rw [net, pin, hs.2, he]
  exact D.output_iff xs hp

theorem pin_lt {p : Nat} (hp : p < D.count) : D.pin p < D.net.size :=
  (D.output (xs := []) (Nat.zero_le _) hp).1

#print axioms input_spec
#print axioms output

end Decoder
end CCV.DraftCursor
