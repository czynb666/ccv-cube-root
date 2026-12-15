import CCV.Sharing.BackendQuery
import CCV.Sharing.TreeBase
import CCV.Series.Dense
import CCV.Replay.Uniform

namespace CCV.Registers.Post

open CCV.Replay CCV.Sharing CCV.Words CCV.Series

/-- A complete rectangle of input bits, reduced down its columns. Internal
    rows are allocated by `wordTreeB` in postorder; leaves are aliases. -/
def volume (n h : Nat) := 2^h * n
def row (n r i : Nat) := r*n + i
def line (b i : Nat) := b + i

def joinGate (op : Op) (a b : Bus) (_ i : Nat) : Gate := .bin op (a i) (b i)

def zip (op : Op) (n : Nat) (a b : Bus) : Build Bus := fun base =>
  ⟨n, joinGate op a b base, line base⟩

def block (op : Op) (n h : Nat) := wordTreeB (zip op n) (row n 0) h (2^h) (row n)
def dag (op : Op) (n h : Nat) := fromInputs (volume n h) (block op n h)
def family (op : Op) (n : Nat) := dag op n (rounds n)
def output (n h i : Nat) := wordTreeN h n + wordTreeN h n + i

variable {n h lo b i j : Nat} {op : Op}

theorem volume_eq (n h : Nat) : volume n h = wordTreeN h n + n := by
  unfold volume wordTreeN
  rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (show 1 ≤ 2^h from Nat.two_pow_pos _)]

theorem volume_succ (n h : Nat) : volume n (h+1) = volume n h + volume n h := by
  simp only [volume, Nat.pow_succ, Nat.mul_two, Nat.add_mul]

theorem size (op : Op) (n h : Nat) : (dag op n h).size = volume n h + wordTreeN h n := by
  change volume n h + (block op n h (volume n h)).size = _
  rw [block, wordTreeB_size (join := zip op n) (m := n) (fun _ _ _ => rfl)]

theorem count_fit (n : Nat) : 2 * volume n (rounds n) + 2 < (n+2)^3 := by
  have a : 2^rounds n ≤ 2*n+1 := by
    cases n with
    | zero => decide
    | succ n => exact Nat.le_succ_of_le (Nat.le_of_lt (rounds_upper (Nat.succ_pos n)))
  have le := Nat.mul_le_mul_right n a
  unfold volume
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.add_mul, Nat.mul_add, Nat.two_mul,
    Nat.mul_two] at le ⊢
  omega

theorem gates (op : Op) (n : Nat) : (family op n).size ≤ (n+2)^3 := by
  rw [family, size]
  have := count_fit n
  have := volume_eq n (rounds n)
  omega

theorem inputs (op : Op) (n : Nat) : (family op n).inputs ≤ (n+2)^3 := by
  change volume n (rounds n) ≤ _
  have := count_fit n
  omega

def combine (op : Op) (x y : Word) : Word := fun i => match op with
  | .and => .and (x i) (y i)
  | .or => .or (x i) (y i)
  | .xor => .xor (x i) (y i)
  | .nand => .not (.and (x i) (y i))

private theorem combine_eval (op : Op) (x y : Word) (ρ : Env) (i : Nat) :
    (combine op x y i).eval ρ = op.eval ((x i).eval ρ) ((y i).eval ρ) := by cases op <;> rfl

private theorem zip_spec {v : Trace} {ρ : Env} {a c : Bus} {x y : Word} {d : Nat}
    (op : Op) (ha : Rep v ρ b d n a x) (hc : Rep v ρ b d n c y) :
    Spec v b (zip op n a c) n (fun r => Rep v ρ (b+n) (d+1) n r (combine op x y)) := by
  intro he
  have safe : Safe b (zip op n a c b) := fun i hi =>
    And.intro (Nat.lt_of_lt_of_le (ha i hi).lt (Nat.le_add_right b i))
      (Nat.lt_of_lt_of_le (hc i hi).lt (Nat.le_add_right b i))
  refine ⟨rfl, safe, ?_⟩
  intro i hi
  obtain ⟨ev, dep⟩ := he i hi hi (safe i hi)
  change v.val (b+i) = op.eval (v.val (a i)) (v.val (c i)) at ev
  change v.dep (b+i) = max (v.dep (a i)) (v.dep (c i)) + 1 at dep
  rw [(ha i hi).eval, (hc i hi).eval, ← combine_eval] at ev
  exact ⟨Nat.add_lt_add_left hi b, ev,
    Nat.le_trans (Nat.le_of_eq dep) (Nat.succ_le_succ (Nat.max_le.mpr ⟨(ha i hi).depth, (hc i hi).depth⟩))⟩

private def source (n r : Nat) : Word := fun i => .var (row n r i)

private theorem built (op : Op) (n h : Nat) (x : List Bool) :
    Safe (volume n h) (block op n h (volume n h)) ∧
    Rep (dagTrace (dag op n h) x) (inputEnv x) (volume n h + wordTreeN h n) h n
      (block op n h (volume n h)).out
      (wordTree (combine op) (source n 0) h (2^h) (source n)) := by
  have src (r : Nat) (hr : r < 2^h) : Rep (dagTrace (dag op n h) x) (inputEnv x)
      (volume n h) 0 n (row n r) (source n r) := fun i hi =>
    inputs_rep (volume n h) (block op n h) x _ (lane_bound hr hi)
  have spec := wordTreeB_spec (f := source n) (af := row n) h (fun ha hc => zip_spec op ha hc)
    (src 0 (Nat.two_pow_pos _)) src
  obtain ⟨_,hs,hr⟩ := spec.run (extend_exec (inputsDag (volume n h)) (block op n h (volume n h)) x)
  rw [Nat.mul_one, Nat.zero_add] at hr
  exact ⟨hs,hr⟩

def subtree (op : Op) (n h lo : Nat) :=
  wordTreeB (zip op n) (row n 0) h (2^h) (fun r => row n (lo+r))

theorem subtree_zero (op : Op) (n h : Nat) : subtree op n h 0 = block op n h := by
  simp only [subtree, block, Nat.zero_add]

def walk (op : Op) (n h lo b j : Nat) := (subtree op n h lo b).gate j

theorem lookup (hi : i < (dag op n h).size) :
    (dag op n h).gate i = if i < volume n h then .inp i else
      walk op n h 0 (volume n h) (i - volume n h) := by
  rw [walk, subtree_zero]
  exact extend_decode (d := inputsDag (volume n h)) (built op n h []).1 hi

theorem output_eq (op : Op) (n h i : Nat) :
    (block op n h (volume n h)).out i = output n h i := by
  rw [block, output]
  cases h with
  | zero => simp [wordTreeB, pureB, row, wordTreeN]
  | succ t =>
    rw [wordTreeB]
    simp only [seqB, wordTreeB_size (join := zip op n) (m := n) (fun _ _ _ => rfl)]
    change volume n (t+1) + wordTreeN t n + wordTreeN t n + i = _
    rw [volume_eq, wordTreeN_succ]; omega

/-- Independent strided reduction on the original Boolean inputs. -/
def reduce (op : Op) (x : List Bool) (n i : Nat) : Nat → Nat → Bool
  | 0, l => x[l*n+i]?.getD false
  | t+1, l => op.eval (reduce op x n i t l) (reduce op x n i t (l+2^t))

theorem full_split (t : Nat) : min (2^(t+1)) (2^t) = 2^t ∧ 2^(t+1) - 2^t = 2^t := by
  rw [Nat.pow_succ]
  omega

private theorem source_eval (op : Op) (x : List Bool) (n h l i : Nat) :
    (wordTree (combine op) (source n 0) h (2^h) (fun a => source n (l+a)) i).eval (inputEnv x) =
      reduce op x n i h l := by
  induction h generalizing l with
  | zero => rfl
  | succ t ih =>
    rw [wordTree, (full_split t).1, (full_split t).2, combine_eval, reduce]
    simp only [← Nat.add_assoc, ih]

theorem correct (op : Op) (x : List Bool) (h : Nat) (hi : i < n) :
    output n h i < (dag op n h).size ∧ (dag op n h).depth (output n h i) ≤ h ∧
      (dag op n h).eval x (output n h i) = reduce op x n i h 0 := by
  have bit := (built op n h x).2 i hi
  have val := source_eval op x n h 0 i
  simp only [Nat.zero_add] at val
  rw [output_eq] at bit
  rw [size]
  exact ⟨bit.lt, bit.depth, bit.eval.trans val⟩

#print axioms lookup
#print axioms gates
#print axioms correct

end CCV.Registers.Post
