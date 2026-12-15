import CCV.Generator.Code
import CCV.Generator.UnaryCore
import CCV.Generator.GatesDag

namespace CCV.Generator.Gates

open CCV.Replay

private def advance : Cmd := .act fun _ => ⟨.next, .keep, .keep⟩

/-- Transfer one address bit per remaining parameter symbol. -/
private def moveLow : Cmd := .loop (fun v => v.param.isSome)
  (.act fun v => ⟨.next, .pop, .push (v.main.getD false)⟩)

private def probe : Cmd := .loop (fun v => v.main == some false) (Unary.toAux false)

private def clear : Cmd := .loop (fun v => v.main.isSome) (.act fun _ => ⟨.stay, .pop, .keep⟩)

private def answer : Cmd := .branch (fun v => v.q.isSome)
  (.act fun v => ⟨.stay, .push (v.q.getD false), .keep⟩) clear

/-- Drop the comparator side, borrow into the row number, and restore the
    saved position bits. `answer` prepends the requested pin or drains the stack. -/
private def reply (b : Bool) : Prog :=
  .pre (.act fun _ => ⟨.stay, .pop, .keep⟩)
    (.pre Unary.dec (.pre answer (.ret (.bin (op b)))))

/-- A second pass stops one bit earlier, exposing the comparator side. -/
private def node : Prog :=
  .pre (.act fun _ => ⟨.rewind, .keep, .keep⟩)
    (.pre advance (.pre advance (.pre moveLow
      (.branch (fun v => v.main.getD false) (reply true) (reply false)))))

/-- A single closed program. The first pass skips the position, then tests
    the entire row for zero, without changing the address on the input path. -/
def program : Prog := .pre advance (.pre moveLow (.pre probe
  (.branch (fun v => v.main.isSome) (.pre Unary.restore node)
    (.pre Unary.restore (.ret .inp)))))

variable {p r : List Bool} {q : Option Bool} {S : Nat}

private theorem exec_moveLow (lo hi ys : List Bool) (hr : r.length = lo.length)
    (hs : (lo ++ hi).length + ys.length ≤ S) :
    Exec p q S moveLow ⟨r, lo ++ hi, ys⟩ ⟨[], hi, lo.reverse ++ ys⟩ := by
  induction lo generalizing ys r with
  | nil =>
    rw [List.length_eq_zero_iff.mp hr]
    exact .stop rfl hs
  | cons b lo ih =>
    cases r with
    | nil => simp at hr
    | cons c r =>
      have e := ih (b :: ys) (r := r) (by simpa using hr) (by simp at hs ⊢; omega)
      rw [List.reverse_cons, List.append_assoc, List.singleton_append]
      exact .more rfl (.act hs e.start_le) e

private theorem exec_probe (xs ys : List Bool) (hs : xs.length + ys.length ≤ S) :
    ∃ a c, Exec p q S probe ⟨[], xs, ys⟩ ⟨[], a, c⟩ ∧
      c.reverse ++ a = ys.reverse ++ xs ∧ a.head?.isSome = decide (num xs ≠ 0) := by
  induction xs generalizing ys with
  | nil => exact ⟨[], ys, .stop rfl hs, rfl, rfl⟩
  | cons b xs ih =>
    cases b with
    | true =>
      refine ⟨true :: xs, ys, .stop rfl hs, rfl, ?_⟩
      simp [num_cons]
    | false =>
      obtain ⟨a,c,e,eq,flag⟩ := ih (false :: ys) (by simp at hs ⊢; omega)
      rw [List.reverse_cons, List.append_assoc, List.singleton_append] at eq
      exact ⟨a,c,.more rfl (.act hs e.start_le) e,eq,by simp [flag, num_cons]; omega⟩

private theorem dispatch (lo hi : List Bool) (hp : p.length = lo.length + 1)
    {tag : Tag} {out : List Bool}
    (run : Done p q S (if num hi = 0 then .ret .inp else node) ⟨[], lo ++ hi, []⟩ tag out) :
    Done p q S program ⟨p, lo ++ hi, []⟩ tag out := by
  have first := exec_moveLow (p := p) (q := q) (r := p.tail) lo hi []
    (by simp [hp]) run.start_le
  rw [List.append_nil] at first
  obtain ⟨a,c,scan,eq,flag⟩ := exec_probe (p := p) (q := q) hi lo.reverse first.end_le
  have back := Unary.exec_restore (p := p) (q := q) (r := []) a c scan.end_le
  rw [eq, List.reverse_reverse] at back
  refine .pre (.act run.start_le first.start_le) (.pre first (.pre scan ?_))
  by_cases hz : num hi = 0
  · rw [ite_eq_left hz] at run
    exact .no (by simpa [Store.view, hz] using flag) (.pre back run)
  · rw [ite_eq_right hz] at run
    exact .yes (by simpa [Store.view, hz] using flag) (.pre back run)

private theorem exec_clear (xs : List Bool) (hs : xs.length ≤ S) :
    Exec p q S clear ⟨r, xs, []⟩ ⟨r, [], []⟩ := by
  induction xs with
  | nil => exact .stop rfl hs
  | cons b xs ih =>
    have e := ih (Nat.le_of_succ_le hs)
    exact .more rfl (.act hs e.start_le) e

private def output (q : Option Bool) (xs : List Bool) : List Bool :=
  match q with
  | none => []
  | some bit => bit :: xs

private theorem done_reply (b : Bool) (xs : List Bool) (w s : Nat)
    (hs : xs.length + w + 1 ≤ S) :
    Done p q S (reply b) ⟨[], b :: word w (s+1), xs.reverse⟩
      (.bin (op b)) (output q (xs ++ word w s)) := by
  have dec := Unary.exec_propagate (p := p) (q := q) (r := []) (S := S) false
    (word w (s+1)) xs.reverse (by simp; omega)
  rw [Unary.ripple_dec, List.reverse_reverse] at dec
  refine .pre (.act (by simp [Store.cost]; omega) dec.start_le) (.pre dec ?_)
  have bound : (xs ++ word w s).length + 1 ≤ S := by simpa using hs
  cases q with
  | none => exact .pre (.no rfl (exec_clear _ (Nat.le_of_succ_le bound))) (.ret (Nat.zero_le _))
  | some bit => exact .pre (.yes rfl (.act dec.end_le bound)) (.ret bound)

private theorem done_node (b : Bool) (xs : List Bool) (w s : Nat)
    (hp : p.length = xs.length + 2) (hs : xs.length + w + 1 ≤ S) :
    Done p q S node ⟨[], xs ++ b :: word w (s+1), []⟩
      (.bin (op b)) (output q (xs ++ word w s)) := by
  have split := exec_moveLow (p := p) (q := q) (r := p.tail.tail) (S := S) xs
    (b :: word w (s+1)) [] (by simp [hp]) (by simp; omega)
  rw [List.append_nil] at split
  have e := done_reply (p := p) (q := q) b xs w s hs
  refine .pre (.act split.start_le split.start_le) (.pre (.act split.start_le split.start_le)
    (.pre (.act split.start_le split.start_le) (.pre split ?_)))
  cases b with
  | false => exact .no rfl e
  | true => exact .yes rfl e

variable {h i j : Nat}

theorem word_addr (s w : Nat) (hj : j < width h) :
    word (h+1+w) (addr h s j) = word (h+1) j ++ word w s := by
  have e : addr h s j / 2 ^ (h+1) = s := (unpack s hj).1
  rw [Unary.word_split, e, addr, Nat.add_comm (s * width h), width, Unary.word_add_mul_pow]

private theorem out_bit (b : Bool) (s w : Nat) (hj : j < 2 ^ h) (q : Option Bool) :
    (Gate.bin (op b) (addr h s (2*j)) (addr h s (2*j+1))).out (h+1+w) q =
      output q (word h j ++ word w s) := by
  cases q with
  | none => rfl
  | some bit =>
    have hl : 2*j + bit.toNat < width h := by cases bit <;> simp [width_eq] <;> omega
    have e : (if bit then addr h s (2*j+1) else addr h s (2*j)) = addr h s (2*j+bit.toNat) :=
      by cases bit <;> rfl
    rw [Gate.out, e, word_addr s w hl, Unary.word_cons]
    rfl

/-- The high field may have any sufficient width. Its length is never read
    as a number; the low field is delimited using the actual parameter head. -/
theorem done {w : Nat} (hp : p.length = h+2) (hw : h+2 ≤ 2 ^ w)
    (hi : i < (dag h).size) (q : Option Bool) :
    Done p q (h+1+w) program ⟨p, word (h+1+w) i, []⟩
      ((dag h).gate i).tag (((dag h).gate i).out (h+1+w) q) := by
  obtain ⟨s,b,j,hs,hj,rfl⟩ := split_addr hi
  have hl := lane_lt b hj
  have fit := Nat.lt_of_lt_of_le hs hw
  rw [word_addr s w hl]
  apply dispatch _ _ (by rw [length_word]; exact hp)
  rw [num_word fit]
  cases s with
  | zero =>
    rw [gate_zero hl, Gate.out, word_addr 0 w hl]
    exact .ret (by simp)
  | succ s =>
    rw [ite_eq_right (Nat.succ_ne_zero s), gate_succ s b hj, out_bit b s w hj q,
      lane, Unary.word_fill_high b hj, List.append_assoc, List.singleton_append]
    exact done_node b (word h j) w s (by simpa using hp) (by simp; omega)

#print axioms word_addr
#print axioms done

end CCV.Generator.Gates
