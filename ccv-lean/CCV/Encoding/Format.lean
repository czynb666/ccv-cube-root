import CCV.Model.Machine
import CCV.Words.Base

namespace CCV.Encoding

open Model Words

structure Row where
  tag : Nat
  p : Nat
  q : Nat
  deriving DecidableEq

def stride (w : Nat) : Nat := 3 + w + w

def readRow (w i : Nat) (x : Nat → Bool) : Row where
  tag := val x 3 (fun k => .var (i * stride w + k))
  p := val x w (fun k => .var (i * stride w + 3 + k))
  q := val x w (fun k => .var (i * stride w + 3 + w + k))

/-- Unused fields must be zero. Port validity is checked separately. -/
def Row.decode (r : Row) : Option BGate :=
  match r.tag with
  | 0 => if r.p = 0 ∧ r.q = 0 then some .pad else none
  | 1 => if r.q = 0 then some (.input r.p) else none
  | 2 => if r.p ≤ 1 ∧ r.q = 0 then some (.const (r.p == 1)) else none
  | 3 => if r.q = 0 then some (.drop r.p) else none
  | 4 => if r.q = 0 then some (.copy r.p) else none
  | 5 => if r.q = 0 then some (.neg r.p) else none
  | 6 => some (.cmp r.p r.q)
  | _ => none

def decodeNet (w : Nat) : Nat → (Nat → Bool) → Option (List BGate)
  | 0, _ => some []
  | n + 1, x => (decodeNet w n x).bind fun gs =>
      (readRow w n x).decode.map fun g => gs ++ [g]

theorem decodeNet_iff {w n : Nat} {x : Nat → Bool} {gs : List BGate} :
    decodeNet w n x = some gs ↔
    gs.length = n ∧ ∀ i, i < n → (readRow w i x).decode = gs[i]? := by
  induction n generalizing gs with
  | zero => simp [decodeNet, eq_comm]
  | succ n ih =>
    rw [decodeNet, Option.bind_eq_some_iff]
    constructor
    · rintro ⟨ys, hy, ht⟩
      obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp ht
      obtain ⟨hl, hys⟩ := ih.mp hy
      refine ⟨by simp [hl], fun i hi => ?_⟩
      by_cases h : i < n
      · rw [List.getElem?_append_left (by omega)]
        exact hys i h
      · have : i = n := by omega
        subst i
        rw [List.getElem?_append_right (by omega)]
        simp [hl, hg]
    · rintro ⟨hl, rows⟩
      refine ⟨gs.take n, ih.mpr ⟨by simp [hl], ?_⟩, ?_⟩
      · intro i hi
        simp [hi, rows i (by omega)]
      · rw [rows n (by omega), List.getElem?_eq_getElem (by omega), Option.map_some]
        have h := List.take_add_one (l := gs) (i := n)
        rw [List.getElem?_eq_getElem (by omega), ← hl, List.take_length] at h
        exact congrArg some h.symm

end CCV.Encoding
