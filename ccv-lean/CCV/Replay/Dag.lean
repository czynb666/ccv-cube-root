import Init

namespace CCV.Replay

/-- NAND with equal parents implements negation. Fan-out is unrestricted. -/
inductive Op where
  | and | or | xor | nand
  deriving DecidableEq, Repr

def Op.eval : Op → Bool → Bool → Bool
  | .and, a, b => a && b
  | .or, a, b => a || b
  | .xor, a, b => a ^^ b
  | .nand, a, b => !(a && b)

inductive Gate where
  | lit (b : Bool)
  | inp (j : Nat)
  | bin (op : Op) (l r : Nat)
  deriving DecidableEq, Repr

def Gate.Valid (inputs i : Nat) : Gate → Prop
  | .lit _ => True
  | .inp j => j < inputs
  | .bin _ l r => l < i ∧ r < i

/-- Only the prefix `[0, size)` is part of the circuit. -/
structure Dag where
  size : Nat
  inputs : Nat
  gate : Nat → Gate
  wf : ∀ i, i < size → (gate i).Valid inputs i

variable {α : Type}

def Gate.fold (lit : Bool → α) (inp : Nat → α) (bin : Op → α → α → α)
    (t : Nat → α) : Gate → α
  | .lit b => lit b
  | .inp j => inp j
  | .bin op l r => bin op (t l) (t r)

namespace Dag

variable (d : Dag) {i j l r : Nat} {op : Op} {b : Bool}

theorem inp_lt (hi : i < d.size) (h : d.gate i = .inp j) : j < d.inputs := by
  have v := d.wf i hi
  rw [h] at v
  exact v

theorem bin_lt (hi : i < d.size) (h : d.gate i = .bin op l r) : l < i ∧ r < i := by
  have v := d.wf i hi
  rw [h] at v
  exact v

theorem bin_lt_size (hi : i < d.size) (h : d.gate i = .bin op l r) :
    l < d.size ∧ r < d.size :=
  ⟨Nat.lt_trans (d.bin_lt hi h).1 hi, Nat.lt_trans (d.bin_lt hi h).2 hi⟩

/-- Structural induction on the dependency relation, including shared nodes. -/
theorem gate_induction {P : Nat → Prop} (hi : i < d.size)
    (hlit : ∀ i b, i < d.size → d.gate i = .lit b → P i)
    (hinp : ∀ i j, i < d.size → d.gate i = .inp j → P i)
    (hbin : ∀ i op l r, i < d.size → d.gate i = .bin op l r → P l → P r → P i) :
    P i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    cases h : d.gate i with
    | lit b => exact hlit i b hi h
    | inp j => exact hinp i j hi h
    | bin op l r =>
      have lt := d.bin_lt hi h
      have sz := d.bin_lt_size hi h
      exact hbin i op l r hi h (ih l lt.1 sz.1) (ih r lt.2 sz.2)

section Table

variable (lit : Bool → α) (inp : Nat → α) (bin : Op → α → α → α)

/-- One forward sweep, appending one gate result to the table per step. -/
def table : Nat → Nat → α
  | 0 => fun _ => lit false
  | n + 1 =>
    let t := table n
    let v := (d.gate n).fold lit inp bin t
    fun i => if i = n then v else t i

theorem table_entry {n : Nat} (h : i < n) :
    d.table lit inp bin n i = (d.gate i).fold lit inp bin (d.table lit inp bin i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : i = n
    · subst i
      simp [table]
    · simpa only [table, ite_eq_right e] using ih (by omega)

theorem table_eq (hi : i < d.size) :
    d.table lit inp bin d.size i = (d.gate i).fold lit inp bin (d.table lit inp bin d.size) := by
  rw [d.table_entry lit inp bin hi]
  cases h : d.gate i with
  | lit | inp => rfl
  | bin op l r =>
    have hlr := d.bin_lt hi h
    have hsz := d.bin_lt_size hi h
    rw [Gate.fold, Gate.fold, d.table_entry lit inp bin hlr.1,
        d.table_entry lit inp bin hlr.2, d.table_entry lit inp bin hsz.1,
        d.table_entry lit inp bin hsz.2]

/-- Any assignment satisfying the local gate equations agrees with the sweep. -/
theorem table_unique (t : Nat → α)
    (ht : ∀ i, i < d.size → t i = (d.gate i).fold lit inp bin t) (hi : i < d.size) :
    t i = d.table lit inp bin d.size i := by
  refine d.gate_induction (P := fun j => t j = d.table lit inp bin d.size j) hi ?_ ?_ ?_
  · intro j b hj h
    rw [ht j hj, d.table_eq lit inp bin hj, h]
    rfl
  · intro j k hj h
    rw [ht j hj, d.table_eq lit inp bin hj, h]
    rfl
  · intro j op l r hj h hl hr
    rw [ht j hj, d.table_eq lit inp bin hj, h, Gate.fold, Gate.fold, hl, hr]

end Table

/-- Read-only inputs are zero-extended. Neither semantics uses a replay path. -/
def eval (x : List Bool) : Nat → Bool :=
  d.table id (fun j => x[j]?.getD false) Op.eval d.size

def depth : Nat → Nat :=
  d.table (fun _ => 0) (fun _ => 0) (fun _ a b => max a b + 1) d.size

theorem eval_eq (x : List Bool) (hi : i < d.size) :
    d.eval x i = (d.gate i).fold id (fun j => x[j]?.getD false) Op.eval (d.eval x) :=
  d.table_eq _ _ _ hi

theorem depth_eq (hi : i < d.size) :
    d.depth i = (d.gate i).fold (fun _ => 0) (fun _ => 0) (fun _ a b => max a b + 1) d.depth :=
  d.table_eq _ _ _ hi

theorem eval_lit (x : List Bool) (hi : i < d.size) (h : d.gate i = .lit b) :
    d.eval x i = b := by rw [d.eval_eq x hi, h]; rfl

theorem eval_inp (x : List Bool) (hi : i < d.size) (h : d.gate i = .inp j) :
    d.eval x i = x[j]?.getD false := by rw [d.eval_eq x hi, h]; rfl

theorem eval_bin (x : List Bool) (hi : i < d.size) (h : d.gate i = .bin op l r) :
    d.eval x i = op.eval (d.eval x l) (d.eval x r) := by rw [d.eval_eq x hi, h]; rfl

theorem depth_lit (hi : i < d.size) (h : d.gate i = .lit b) :
    d.depth i = 0 := by rw [d.depth_eq hi, h]; rfl

theorem depth_inp (hi : i < d.size) (h : d.gate i = .inp j) :
    d.depth i = 0 := by rw [d.depth_eq hi, h]; rfl

theorem depth_bin (hi : i < d.size) (h : d.gate i = .bin op l r) :
    d.depth i = max (d.depth l) (d.depth r) + 1 := by rw [d.depth_eq hi, h]; rfl

theorem depth_bin_lt (hi : i < d.size) (h : d.gate i = .bin op l r) :
    d.depth l < d.depth i ∧ d.depth r < d.depth i := by
  rw [d.depth_bin hi h]
  omega

theorem eval_unique (x : List Bool) (v : Nat → Bool)
    (hv : ∀ j, j < d.size → v j = (d.gate j).fold id (fun k => x[k]?.getD false) Op.eval v)
    (hi : i < d.size) : v i = d.eval x i :=
  d.table_unique _ _ _ v hv hi

theorem eval_congr {x y : List Bool}
    (hxy : ∀ k, k < d.inputs → x[k]?.getD false = y[k]?.getD false) (hi : i < d.size) :
    d.eval x i = d.eval y i := by
  apply d.eval_unique y (d.eval x) _ hi
  intro j hj
  rw [d.eval_eq x hj]
  cases h : d.gate j with
  | lit | bin => rfl
  | inp k => exact hxy k (d.inp_lt hj h)

/-- Structural depth is the least natural-valued, strictly decreasing rank. -/
theorem depth_le_rank (rank : Nat → Nat)
    (hrank : ∀ j op l r, j < d.size → d.gate j = .bin op l r →
      rank l < rank j ∧ rank r < rank j) (hi : i < d.size) : d.depth i ≤ rank i := by
  refine d.gate_induction (P := fun j => d.depth j ≤ rank j) hi ?_ ?_ ?_
  · intro j b hj h
    rw [d.depth_lit hj h]
    exact Nat.zero_le _
  · intro j k hj h
    rw [d.depth_inp hj h]
    exact Nat.zero_le _
  · intro j op l r hj h hl hr
    have := hrank j op l r hj h
    rw [d.depth_bin hj h]
    omega

theorem depth_le_index (hi : i < d.size) : d.depth i ≤ i :=
  d.depth_le_rank id (fun _ _ _ _ hj h => d.bin_lt hj h) hi

theorem depth_lt_size (hi : i < d.size) : d.depth i < d.size :=
  Nat.lt_of_le_of_lt (d.depth_le_index hi) hi

/-- A dependency path in root-first order. `false` chooses the left input. -/
inductive Descent (d : Dag) : Nat → List Bool → Nat → Prop where
  | nil {i : Nat} (hi : i < d.size) : Descent d i [] i
  | cons {i j l r : Nat} {op : Op} {p : List Bool}
      (b : Bool) (hi : i < d.size) (h : d.gate i = .bin op l r)
      (tail : Descent d (if b then r else l) p j) : Descent d i (b :: p) j

namespace Descent

variable {d : Dag} {p q : List Bool} {k : Nat}

theorem target (hp : d.Descent i p j) : j < d.size := by
  induction hp with
  | nil hi => exact hi
  | cons _ _ _ _ ih => exact ih

theorem append (hp : d.Descent i p j) (hq : d.Descent j q k) :
    d.Descent i (p ++ q) k := by
  induction hp with
  | nil => exact hq
  | cons b hi h _ ih => exact .cons b hi h (ih hq)

theorem snoc (hp : d.Descent i p j) (b : Bool) (h : d.gate j = .bin op l r) :
    d.Descent i (p ++ [b]) (if b then r else l) := by
  refine hp.append (.cons b hp.target h (.nil ?_))
  have sz := d.bin_lt_size hp.target h
  cases b
  · exact sz.1
  · exact sz.2

theorem unique (hp : d.Descent i p j) (hp' : d.Descent i p k) : j = k := by
  induction hp generalizing k with
  | nil => cases hp'; rfl
  | cons b hi h _ ih =>
    cases hp' with
    | cons _ _ h' tail =>
      cases h.symm.trans h'
      exact ih tail

theorem depth_bound (hp : d.Descent i p j) : p.length + d.depth j ≤ d.depth i := by
  induction hp with
  | nil => simp
  | cons b hi h _ ih =>
    have := d.depth_bin_lt hi h
    rw [List.length_cons]
    cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] at ih <;> omega

end Descent

theorem longest_descent (hi : i < d.size) :
    ∃ p j, d.Descent i p j ∧ p.length = d.depth i ∧ d.depth j = 0 := by
  refine d.gate_induction (P := fun k =>
    ∃ p j, d.Descent k p j ∧ p.length = d.depth k ∧ d.depth j = 0) hi ?_ ?_ ?_
  · intro k b hk h
    have e := d.depth_lit hk h
    exact ⟨[], k, .nil hk, e.symm, e⟩
  · intro k a hk h
    have e := d.depth_inp hk h
    exact ⟨[], k, .nil hk, e.symm, e⟩
  · intro k op l r hk h hl hr
    by_cases he : d.depth r ≤ d.depth l
    · obtain ⟨p, j, hp, len, e⟩ := hl
      refine ⟨false :: p, j, .cons false hk h hp, ?_, e⟩
      rw [List.length_cons, d.depth_bin hk h]
      omega
    · obtain ⟨p, j, hp, len, e⟩ := hr
      refine ⟨true :: p, j, .cons true hk h hp, ?_, e⟩
      rw [List.length_cons, d.depth_bin hk h]
      omega

theorem depth_le_iff {n : Nat} (hi : i < d.size) :
    d.depth i ≤ n ↔ ∀ p j, d.Descent i p j → p.length ≤ n := by
  constructor
  · intro hn p j hp
    have := hp.depth_bound
    omega
  · intro h
    obtain ⟨p, j, hp, len, _⟩ := d.longest_descent hi
    exact len ▸ h p j hp

/-- Gates 3 and 4 share the AND at gate 2, in different input positions. -/
def diamond : Dag where
  size := 6
  inputs := 2
  gate
    | 0 => .inp 0
    | 1 => .inp 1
    | 2 => .bin .and 0 1
    | 3 => .bin .xor 0 2
    | 4 => .bin .xor 2 1
    | 5 => .bin .or 3 4
    | _ => .lit false
  wf := by
    intro i hi
    have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Gate.Valid]

theorem diamond_shared :
    diamond.Descent 5 [false, true] 2 ∧ diamond.Descent 5 [true, false] 2 := by
  have h5 : diamond.gate 5 = .bin .or 3 4 := rfl
  have h3 : diamond.gate 3 = .bin .xor 0 2 := rfl
  have h4 : diamond.gate 4 = .bin .xor 2 1 := rfl
  exact ⟨.cons false (by decide) h5 (.cons true (by decide) h3 (.nil (by decide))),
         .cons true (by decide) h5 (.cons false (by decide) h4 (.nil (by decide)))⟩

theorem diamond_depth : diamond.depth 5 = 3 := rfl

theorem diamond_eval (a b : Bool) : diamond.eval [a, b] 5 = (a ^^ b) := by
  cases a <;> cases b <;> rfl

/-- A chain with both pins tied to the same predecessor at every step. -/
def tied (n : Nat) : Dag where
  size := n + 1
  inputs := 1
  gate
    | 0 => .inp 0
    | k + 1 => .bin .and k k
  wf := by intro k _; cases k <;> simp [Gate.Valid]

theorem tied_spec (n : Nat) (x : List Bool) {k : Nat} (hk : k ≤ n) :
    (tied n).depth k = k ∧ (tied n).eval x k = x[0]?.getD false ∧
      ∀ p : List Bool, p.length = k → (tied n).Descent k p 0 := by
  have hi : k < (tied n).size := Nat.lt_succ_of_le hk
  induction k with
  | zero =>
    have h : (tied n).gate 0 = .inp 0 := rfl
    refine ⟨(tied n).depth_inp hi h, (tied n).eval_inp x hi h, ?_⟩
    intro p hp
    rw [List.length_eq_zero_iff.mp hp]
    exact .nil hi
  | succ k ih =>
    have h : (tied n).gate (k + 1) = .bin .and k k := rfl
    obtain ⟨hd, he, hp⟩ := ih (by omega) (by omega)
    rw [(tied n).depth_bin hi h, (tied n).eval_bin x hi h, hd, he]
    refine ⟨by simp, by simp [Op.eval], ?_⟩
    rintro (_ | ⟨b, p⟩) len
    · simp at len
    · apply Descent.cons b hi h
      simpa using hp p (by simpa using len)

#print axioms table_unique
#print axioms eval_eq
#print axioms eval_unique
#print axioms eval_congr
#print axioms depth_bin
#print axioms depth_le_rank
#print axioms depth_lt_size
#print axioms Descent.unique
#print axioms Descent.depth_bound
#print axioms longest_descent
#print axioms depth_le_iff
#print axioms diamond_shared
#print axioms diamond_eval
#print axioms diamond_depth
#print axioms tied_spec

end Dag
end CCV.Replay
