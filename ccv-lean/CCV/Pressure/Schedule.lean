import CCV.Pressure.Base

namespace CCV.Pressure

abbrev Pairs := List (Nat × Nat)

/-- In phase `n+1` the two new wires occupy lane 0. The other lanes are
the reversed opposite lanes of phase `n`. Columns take the meet. -/
def lane : Nat → Bool → Nat → Nat
  | 0, _, _ => 0
  | n+1, s, 0 => 2*n + s.toNat
  | n+1, s, i+1 => lane n (!s) (n-1-i)

abbrev col (k b : Nat) := lane k true b
abbrev row (k a : Nat) := lane k false a

def line (k a : Nat) : Nat → Pairs
  | 0 => []
  | b+1 => line k a b ++ [(col k b, row k a)]

def square (k : Nat) : Nat → Pairs
  | 0 => []
  | a+1 => square k a ++ line k a k

def phases : Nat → Pairs
  | 0 => []
  | n+1 => phases n ++ square (n+1) (n+1)

/-- The first wire in each block carries the root of its meet tree. -/
def tree (i : Nat) : Nat → Pairs
  | 0 => []
  | n+1 => tree i n ++ tree (i + 2^n) n ++ [(i, i + 2^n)]

def width (d : Nat) := 2*d + 17
def treeStart (d : Nat) := 2*d + 1
def output (d : Nat) := col d 0
def program (d : Nat) : Pairs :=
  phases d ++ tree (treeStart d) 4 ++ [(output d, treeStart d)]

def squares (d : Nat) : Nat := ((List.range d).map (fun i => (i+1)^2)).sum
def size (d : Nat) : Nat := 16 + squares d

def Legal (w : Nat) (ps : Pairs) : Prop :=
  ∀ p ∈ ps, p.1 < w ∧ p.2 < w ∧ p.1 ≠ p.2

variable {k i j a b n d : Nat} {s t : Bool} {p : Nat × Nat}

theorem lane_lt (s : Bool) (hi : i < k) : lane k s i < 2*k := by
  induction k generalizing s i with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero => cases s <;> simp [lane] <;> omega
    | succ i =>
      rw [lane]
      have := ih (!s) (show k-1-i < k by omega)
      omega

theorem lane_unique (hi : i < k) (hj : j < k) (eq : lane k s i = lane k t j) :
    s = t ∧ i = j := by
  induction k generalizing s t i j with
  | zero => omega
  | succ k ih =>
    cases i <;> cases j <;> rw [lane, lane] at eq
    · cases s <;> cases t <;> simp_all
    · rename_i j
      have := lane_lt (!t) (show k-1-j < k by omega)
      omega
    · rename_i i
      have := lane_lt (!s) (show k-1-i < k by omega)
      omega
    · rename_i i j
      obtain ⟨e,f⟩ := ih (show k-1-i < k by omega) (show k-1-j < k by omega) eq
      exact ⟨by simpa using e, by omega⟩

theorem col_ne_row (hb : b < k) (ha : a < k) : col k b ≠ row k a := by
  intro h
  have := (lane_unique hb ha h).1
  contradiction

theorem line_mem (h : p ∈ line k a b) : ∃ j < b, p = (col k j, row k a) := by
  induction b with
  | zero => simp [line] at h
  | succ b ih =>
    rw [line, List.mem_append, List.mem_singleton] at h
    rcases h with h | h
    · obtain ⟨j,hj,e⟩ := ih h
      exact ⟨j,by omega,e⟩
    · exact ⟨b,by omega,h⟩

theorem square_mem (h : p ∈ square k a) : ∃ i < a, ∃ j < k, p = (col k j, row k i) := by
  induction a with
  | zero => simp [square] at h
  | succ a ih =>
    rw [square, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨i,hi,e⟩ := ih h
      exact ⟨i,by omega,e⟩
    · exact ⟨a,by omega,line_mem h⟩

theorem phases_legal (d : Nat) : Legal (2*d) (phases d) := by
  induction d with
  | zero => simp [Legal, phases]
  | succ d ih =>
    intro p h
    rw [phases, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨hl,hr,hne⟩ := ih p h
      exact ⟨by omega,by omega,hne⟩
    · obtain ⟨i,hi,j,hj,rfl⟩ := square_mem h
      exact ⟨lane_lt true hj,lane_lt false hi,col_ne_row hj hi⟩

theorem tree_mem (h : p ∈ tree i n) : i ≤ p.1 ∧ p.1 < p.2 ∧ p.2 < i + 2^n := by
  induction n generalizing i with
  | zero => simp [tree] at h
  | succ n ih =>
    rw [tree, List.mem_append, List.mem_append, List.mem_singleton] at h
    rw [Nat.pow_succ]
    have hp : 0 < 2^n := Nat.pow_pos (by decide)
    rcases h with (h | h) | rfl
    · have := ih h; omega
    · have := ih h; omega
    · simp only; omega

theorem output_lt (d : Nat) : output d < treeStart d := by
  cases d with
  | zero => decide
  | succ n =>
    have h := lane_lt true (show 0 < n+1 by omega)
    unfold output col treeStart
    omega

theorem program_legal (d : Nat) : Legal (width d) (program d) := by
  intro p h
  rw [program, List.mem_append, List.mem_append, List.mem_singleton] at h
  have ho := output_lt d
  have he : treeStart d + 2^4 = width d := by unfold treeStart width; omega
  rcases h with (h | h) | rfl
  · have := phases_legal d p h
    unfold width
    omega
  · have := tree_mem h; omega
  · simp only; omega

theorem squares_succ (d : Nat) : squares (d+1) = squares d + (d+1)^2 := by
  simp [squares, List.range_succ]

@[simp] theorem line_length (k a b : Nat) : (line k a b).length = b := by
  induction b <;> simp_all [line]

@[simp] theorem square_length (k a : Nat) : (square k a).length = a * k := by
  induction a <;> simp_all [square, Nat.succ_mul]

theorem phases_length (d : Nat) : (phases d).length = squares d := by
  induction d with
  | zero => rfl
  | succ d ih => simp [phases, ih, squares_succ, Nat.pow_two]

theorem tree_length (i n : Nat) : (tree i n).length + 1 = 2^n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [tree, List.length_append, List.length_singleton, Nat.pow_succ]
    have := ih i
    have := ih (i+2^n)
    omega

theorem program_length (d : Nat) : (program d).length = size d := by
  simp only [program, List.length_append, List.length_singleton, phases_length, size]
  have := tree_length (treeStart d) 4
  omega

#print axioms program_legal
#print axioms program_length

end CCV.Pressure
