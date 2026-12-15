import CCV.Registers.PostDag

namespace CCV.Registers.Post

open CCV.Sharing CCV.Replay

variable {op : Op} {n h j : Nat}

private theorem seq_gate (x : Build Bus) (f : Bus → Build Bus) (b j : Nat) :
    (seqB x f b).gate j = if j < (x b).size then (x b).gate j else
      (f (x b).out (b+(x b).size)).gate (j-(x b).size) := rfl

theorem subtree_size (op : Op) (n h l b : Nat) :
    (subtree op n h l b).size = wordTreeN h n :=
  wordTreeB_size (join := zip op n) (fun _ _ _ => rfl) _ _ _ _ _

theorem subtree_step (op : Op) (n h l : Nat) :
    subtree op n (h+1) l = seqB (subtree op n h l) (fun a =>
      seqB (subtree op n h (l+2^h)) (fun c => zip op n a c)) := by
  unfold subtree
  rw [wordTreeB, (full_split h).1, (full_split h).2]
  simp only [Nat.add_assoc]

theorem walk_left (op : Op) (l b : Nat) (hj : j < wordTreeN h n) :
    walk op n (h+1) l b j = walk op n h l b j := by
  have lt : j < (subtree op n h l b).size := by rwa [subtree_size]
  rw [walk, subtree_step, seq_gate, ite_eq_left lt]
  rfl

theorem walk_right (op : Op) (l b : Nat) (hl : wordTreeN h n ≤ j)
    (hr : j - wordTreeN h n < wordTreeN h n) :
    walk op n (h+1) l b j = walk op n h (l+2^h) (b+wordTreeN h n) (j-wordTreeN h n) := by
  have ge : ¬j < (subtree op n h l b).size := by rw [subtree_size]; omega
  rw [walk, subtree_step, seq_gate, ite_eq_right ge, subtree_size]
  have lt : j - wordTreeN h n < (subtree op n h (l+2^h) (b+wordTreeN h n)).size := by
    rwa [subtree_size]
  rw [seq_gate, ite_eq_left lt]
  rfl

private theorem walk_last (op : Op) (n h l b j : Nat) (hj : wordTreeN h n + wordTreeN h n ≤ j) :
    let k := j - wordTreeN h n - wordTreeN h n
    walk op n (h+1) l b j = .bin op ((subtree op n h l b).out k)
      ((subtree op n h (l+2^h) (b+wordTreeN h n)).out k) := by
  have ge : ¬j < (subtree op n h l b).size := by rw [subtree_size]; omega
  rw [walk, subtree_step, seq_gate, ite_eq_right ge, subtree_size]
  have ge' : ¬j - wordTreeN h n < (subtree op n h (l+2^h) (b+wordTreeN h n)).size := by
    rw [subtree_size]; omega
  rw [seq_gate, ite_eq_right ge', subtree_size]
  rfl

private theorem out_last (op : Op) (n h l b i : Nat) :
    (subtree op n (h+1) l b).out i = b + wordTreeN h n + wordTreeN h n + i := by
  rw [subtree_step, seqB, subtree_size, seqB, subtree_size]
  rfl

theorem walk_leaf (op : Op) (n l b j : Nat) :
    walk op n 1 l b j = .bin op (l*n+j) (l*n+j+n) := by
  rw [walk_last op n 0 l b j (by simp [wordTreeN])]
  simp [subtree, wordTreeB, pureB, row, wordTreeN, Nat.succ_mul, Nat.add_right_comm]

/-- At an internal merge, subtract one child volume and one row width
    respectively from the absolute address. -/
theorem walk_node (op : Op) (l b : Nat) (hh : 0 < h) (hj : wordTreeN h n + wordTreeN h n ≤ j) :
    walk op n (h+1) l b j = .bin op (b+j-volume n h) (b+j-n) := by
  cases h with
  | zero => omega
  | succ h =>
    rw [walk_last op _ _ _ _ _ hj]
    rw [out_last, out_last, volume_eq, wordTreeN_succ]
    rw [wordTreeN_succ] at hj
    congr 1 <;> omega

#print axioms walk_left
#print axioms walk_right
#print axioms walk_leaf
#print axioms walk_node

end CCV.Registers.Post
