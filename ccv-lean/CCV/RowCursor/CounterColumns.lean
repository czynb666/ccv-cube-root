import CCV.RowCursor.CounterCarry
import CCV.Encoding.Counter

namespace CCV.RowCursor.Count
open Registers IndexExpr Encoding

private abbrev Digit := Expr 5 → Rule 5
private abbrev Columns := Digit × Digit

/-- Each carry uses the previous column of all three operands. -/
private def save (a b c : Digit) : Columns :=
  (fun i => .xor (.xor (a i) (b i)) (c i), fun i =>
    let j := i-1
    .iteLt i 1 (.lit false) (.or (.and (a j) (b j)) (.and (.xor (a j) (b j)) (c j))))

private def merge (l r : Columns) : Columns :=
  let u := save l.1 l.2 r.1
  save u.1 u.2 r.2

private def request (s a n : Expr 5) : Columns :=
  (fun i => call s a n i 0, fun i => call s a n i 1)

private def width (s n : Expr 5) : Expr 5 := .iteLt n (s/2) n (s/2)

private def node (s a n : Expr 5) : Columns :=
  let l := width s n
  merge (request (s/2) a l) (request (s/2) (a+l) (n-l))

private def columnRule : Rule 5 :=
  let s : Expr 5 := .var 0
  let a : Expr 5 := .var 1
  let n : Expr 5 := .var 2
  let i : Expr 5 := .var 3
  let p : Expr 5 := .var 4
  let leaf : Rule 5 := .iteLt p 1
    (.iteLt i 1 (.iteLt n 1 (.lit false) (.out a)) (.lit false)) (.lit false)
  let t := node s a n
  .iteLt s 2 leaf (.iteLt p 1 (t.1 i) (t.2 i))

private def Reads (z cap : Nat) (out : Words.Word) (go : Bank 5 → Words.Expr) (x : Bank 5)
    (a : Digit) (A : Words.Word) : Prop :=
  ∀ i, i.eval z x ≤ cap → (a i).eval z cap out go x = A (i.eval z x)

private def ReadsPair (z cap : Nat) (out : Words.Word) (go : Bank 5 → Words.Expr) (x : Bank 5)
    (l : Columns) (L : Counter.Pair) : Prop :=
  Reads z cap out go x l.1 L.1 ∧ Reads z cap out go x l.2 L.2

private def Returns (cap : Nat) (go : Bank 5 → Words.Expr) (s a n : Nat) (L : Counter.Pair) : Prop :=
  ∀ i, i ≤ cap → go (frame s a n i 0) = L.1 i ∧ go (frame s a n i 1) = L.2 i

section
variable {z cap : Nat} {out : Words.Word} {go : Bank 5 → Words.Expr} {x : Bank 5}

private theorem reads_save {a b c : Digit} {A B C : Words.Word}
    (ha : Reads z cap out go x a A) (hb : Reads z cap out go x b B)
    (hc : Reads z cap out go x c C) :
    ReadsPair z cap out go x (save a b c) (Counter.save A B C) := by
  constructor
  · intro i hi
    simp only [save, Rule.eval, ha i hi, hb i hi, hc i hi]
    rfl
  · intro i hi
    have hj : (i-1).eval z x ≤ cap := Nat.le_trans (Nat.sub_le (i.eval z x) 1) hi
    simp only [save, Rule.eval, ha _ hj, hb _ hj, hc _ hj]
    change (if i.eval z x < 1 then Words.Expr.lit false else
      .or (.and (A (i.eval z x - 1)) (B (i.eval z x - 1)))
        (.and (.xor (A (i.eval z x - 1)) (B (i.eval z x - 1))) (C (i.eval z x - 1)))) = _
    cases i.eval z x <;> rfl

private theorem reads_merge {l r : Columns} {L R : Counter.Pair}
    (hl : ReadsPair z cap out go x l L) (hr : ReadsPair z cap out go x r R) :
    ReadsPair z cap out go x (merge l r) (Counter.merge L R) := by
  have hu := reads_save hl.1 hl.2 hr.1
  exact reads_save hu.1 hu.2 hr.2

private theorem reads_request (s a n : Expr 5) {L : Counter.Pair} (hc : 1 ≤ cap)
    (hs : s.eval z x ≤ cap) (ha : a.eval z x + n.eval z x ≤ cap)
    (h : Returns cap go (s.eval z x) (a.eval z x) (n.eval z x) L) :
    ReadsPair z cap out go x (request s a n) L := by
  have ha' := Nat.le_trans (Nat.le_add_right ..) ha
  have hn := Nat.le_trans (Nat.le_add_left ..) ha
  constructor
  · intro i hi
    exact (eval_call z cap out go x s a n i 0 hs ha' hn hi (Nat.zero_le _)).trans (h _ hi).1
  · intro i hi
    exact (eval_call z cap out go x s a n i 1 hs ha' hn hi hc).trans (h _ hi).2

end

private theorem run_columns (z cap : Nat) (out : Words.Word) (h a n : Nat)
    (hs : 2^h ≤ cap) (ha : a+n ≤ cap) :
    Returns cap (columnRule.run z cap out (h+1)) (2^h) a n
      (Counter.tree h n (fun j => out (a+j))) := by
  induction h generalizing a n with
  | zero =>
    intro i _
    cases i <;> cases n <;> exact ⟨rfl, rfl⟩
  | succ h ih =>
    rw [Nat.pow_succ] at hs
    have pos := Nat.two_pow_pos h
    let l := min n (2^h)
    have hl : l ≤ n := Nat.min_le_left ..
    let L := Counter.tree h l (fun j => out (a+j))
    let R := Counter.tree h (n-l) (fun j => out (a+l+j))
    let go := columnRule.run z cap out (h+1)
    have left : Returns cap go (2^h) a l L := ih a l (by omega) (by omega)
    have right : Returns cap go (2^h) (a+l) (n-l) R := ih (a+l) (n-l) (by omega) (by omega)
    let s : Expr 5 := .var 0
    let b : Expr 5 := .var 1
    let m : Expr 5 := .var 2
    intro i hi
    let env := fun p => frame (2^(h+1)) a n i p
    have step (p : Nat) : ReadsPair z cap out go (env p) (node s b m) (Counter.merge L R) := by
      have half : (s/2).eval z (env p) = 2^h := by
        change 2^(h+1) / 2 = 2^h
        rw [Nat.pow_succ]
        omega
      have len : (width s m).eval z (env p) = l := by
        change (if n < (s/2).eval z (env p) then n else (s/2).eval z (env p)) = _
        erw [half]
        unfold l
        split <;> omega
      have off : (b + width s m).eval z (env p) = a+l := congrArg (a + ·) len
      have rem : (m - width s m).eval z (env p) = n-l := congrArg (n - ·) len
      apply reads_merge
      · apply reads_request _ _ _ (by omega) (by rw [half]; omega)
        · rw [len]; exact (show a+l ≤ cap by omega)
        · rw [half, len]; exact left
      · apply reads_request _ _ _ (by omega) (by rw [half]; omega)
        · rw [off, rem]; omega
        · rw [half, off, rem]; exact right
    rw [Counter.tree]
    simp only [← Nat.add_assoc]
    change (if 2^(h+1) < 2 then _ else
      ((node s b m).1 (.var 3)).eval z cap out go (env 0)) = _ ∧
      (if 2^(h+1) < 2 then _ else ((node s b m).2 (.var 3)).eval z cap out go (env 1)) = _
    have hbig : ¬ 2^(h+1) < 2 := by rw [Nat.pow_succ]; omega
    erw [ite_eq_right hbig, ite_eq_right hbig]
    exact ⟨(step 0).1 (.var 3) hi, (step 1).2 (.var 3) hi⟩

variable {v : Nat}

/-- Even requests read the sum component; odd requests read the carry. -/
def columns (h s n k : Expr v) (body : Term (v+1)) : Term v :=
  .iter (h+1) (s+n+k) (frame s 0 n (k/2) (k%2)) columnRule body

theorem eval_columns (h s n k : Expr v) (body : Term (v+1)) (z : Nat) (x : Bank v)
    (hs : s.eval z x = 2 ^ h.eval z x) :
    let t := Counter.tree (h.eval z x) (n.eval z x) (fun i => body.eval z (push i x))
    (columns h s n k body).eval z x =
      if k.eval z x % 2 = 0 then t.1 (k.eval z x / 2) else t.2 (k.eval z x / 2) := by
  let out := fun i => body.eval z (push i x)
  let cap := s.eval z x + n.eval z x + k.eval z x
  have hcol := run_columns z cap out (h.eval z x) 0 (n.eval z x)
    (by unfold cap; omega) (by unfold cap; omega) (k.eval z x / 2) (by unfold cap; omega)
  simp only [Nat.zero_add] at hcol
  dsimp only
  rw [columns, Term.eval, eval_frame, hs]
  change columnRule.run z cap out (h.eval z x+1)
    (frame (2 ^ h.eval z x) 0 (n.eval z x) (k.eval z x / 2) (k.eval z x % 2)) = _
  split
  next he => rw [he]; exact hcol.1
  next he => rw [show k.eval z x % 2 = 1 by omega]; exact hcol.2

#print axioms eval_columns

end CCV.RowCursor.Count
