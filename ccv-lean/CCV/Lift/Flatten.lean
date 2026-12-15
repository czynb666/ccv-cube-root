import CCV.Lift.Syntax

namespace CCV.Lift

/-- Arithmetic rows use absolute, zero-based addresses. Both operands may
refer to the same address; rows themselves have no external port syntax. -/
inductive Row (l : Lang) where
  | src (a : l.Src)
  | un (a : l.Un) (i : Nat)
  | bin (a : l.Bin) (i j : Nat)

variable {l : Lang} {V : Type}

def Row.refs : Row l → List Nat
  | .src _ => []
  | .un _ i => [i]
  | .bin _ i j => [i, j]

def Row.eval (r : Row l) (A : Alg l V) (v : Nat → Option V) : Option V :=
  match r with
  | .src a => some (A.src a)
  | .un a i => (v i).map (A.un a)
  | .bin a i j => (v i).bind fun b => (v j).map (A.bin a b)

theorem Row.eval_congr (r : Row l) (A : Alg l V) {v w : Nat → Option V}
    (h : ∀ i ∈ r.refs, v i = w i) : r.eval A v = r.eval A w := by
  cases r with
  | src => rfl
  | un a i => rw [eval, eval, h i (by simp [refs])]
  | bin a i j => rw [eval, eval, h i (by simp [refs]), h j (by simp [refs])]

def Topo (rs : List (Row l)) : Prop :=
  ∀ (i : Nat) (r : Row l), rs[i]? = some r → ∀ j ∈ r.refs, j < i

theorem topo_nil : Topo ([] : List (Row l)) := by simp [Topo]

theorem Topo.snoc {rs : List (Row l)} (ht : Topo rs) (r : Row l)
    (hr : ∀ j ∈ r.refs, j < rs.length) : Topo (rs ++ [r]) := by
  intro i t hi
  by_cases h : i < rs.length
  · rw [List.getElem?_append_left h] at hi
    exact ht i t hi
  · have hb := (List.getElem?_eq_some_iff.mp hi).1
    simp only [List.length_append, List.length_singleton] at hb
    have e : i = rs.length := Nat.le_antisymm (Nat.le_of_lt_succ hb) (Nat.le_of_not_lt h)
    subst i
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hi
    cases Option.some.inj hi
    exact hr

theorem Topo.row_induction {rs : List (Row l)} (ht : Topo rs) {P : Nat → Prop}
    {i : Nat} (hi : i < rs.length)
    (step : ∀ (k : Nat) (r : Row l), rs[k]? = some r → (∀ j ∈ r.refs, P j) → P k) : P i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have hr := List.getElem?_eq_getElem hi
    apply step i rs[i] hr
    intro j hj
    have h := ht i _ hr j hj
    exact ih j h (Nat.lt_trans h hi)

/-- One forward sweep. Invalid reads propagate `none` without requiring
a default value of the semantic type. -/
def values (A : Alg l V) (rs : List (Row l)) : List (Option V) :=
  rs.foldl (fun vs r => vs ++ [r.eval A (fun i => vs[i]?.join)]) []

def read (A : Alg l V) (rs : List (Row l)) (i : Nat) : Option V :=
  (values A rs)[i]?.join

theorem values_length (A : Alg l V) (rs : List (Row l)) :
    (values A rs).length = rs.length := by
  suffices ∀ vs : List (Option V),
      (rs.foldl (fun xs r => xs ++ [r.eval A (fun i => xs[i]?.join)]) vs).length =
        vs.length + rs.length by simpa [values] using this []
  induction rs with
  | nil => simp
  | cons r rs ih =>
    intro vs
    rw [List.foldl_cons, ih, List.length_append, List.length_singleton, List.length_cons,
      Nat.add_assoc, Nat.add_comm 1]

theorem values_snoc (A : Alg l V) (rs : List (Row l)) (r : Row l) :
    values A (rs ++ [r]) = values A rs ++ [r.eval A (read A rs)] := by
  unfold values
  rw [List.foldl_append]
  rfl

theorem read_snoc (A : Alg l V) (rs : List (Row l)) (r : Row l) :
    read A (rs ++ [r]) rs.length = r.eval A (read A rs) := by
  unfold read
  rw [values_snoc, List.getElem?_append_right (Nat.le_of_eq (values_length A rs)),
    values_length, Nat.sub_self]
  rfl

theorem read_snoc_old (A : Alg l V) {rs : List (Row l)} (r : Row l)
    {i : Nat} (hi : i < rs.length) : read A (rs ++ [r]) i = read A rs i := by
  unfold read
  rw [values_snoc, List.getElem?_append_left (by rwa [values_length])]

theorem read_prefix (A : Alg l V) {rs ts : List (Row l)} (h : rs <+: ts)
    {i : Nat} (hi : i < rs.length) : read A ts i = read A rs i := by
  obtain ⟨us, rfl⟩ := h
  induction us generalizing rs with
  | nil => simp
  | cons r us ih =>
    rw [show rs ++ r :: us = (rs ++ [r]) ++ us by simp,
      ih (by simpa using Nat.lt_trans hi (Nat.lt_succ_self _)),
      read_snoc_old A r hi]

/-- The forward sweep solves the simultaneous equations on the full list,
not merely the equations evaluated on successively shorter prefixes. -/
theorem read_eq (A : Alg l V) {rs : List (Row l)} (ht : Topo rs)
    {i : Nat} {r : Row l} (hr : rs[i]? = some r) : read A rs i = r.eval A (read A rs) := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hr
  have hp (n : Nat) : rs.take n <+: rs := ⟨_, List.take_append_drop n rs⟩
  have len : (rs.take i).length = i := by simp [Nat.min_eq_left (Nat.le_of_lt hi)]
  have hs := read_snoc A (rs.take i) rs[i]
  rw [← List.take_succ_eq_append_getElem hi, len] at hs
  have hi' : i < (rs.take (i + 1)).length := by
    rw [List.length_take, Nat.min_eq_left (Nat.succ_le_of_lt hi)]
    exact Nat.lt_succ_self _
  rw [read_prefix A (hp (i + 1)) hi', hs]
  apply Row.eval_congr
  intro j hj
  exact (read_prefix A (hp i) (by rw [len]; exact ht i _ hr j hj)).symm

theorem read_unique (A : Alg l V) {rs : List (Row l)} (ht : Topo rs) (v : Nat → Option V)
    (hv : ∀ (k : Nat) (r : Row l), rs[k]? = some r → v k = r.eval A v)
    {i : Nat} (hi : i < rs.length) : v i = read A rs i := by
  apply ht.row_induction (P := fun k => v k = read A rs k) hi
  intro k r hr ih
  rw [hv k r hr, read_eq A ht hr]
  exact r.eval_congr A ih

theorem read_some (A : Alg l V) {rs : List (Row l)} (ht : Topo rs)
    {i : Nat} (hi : i < rs.length) : ∃ x, read A rs i = some x := by
  apply ht.row_induction (P := fun k => ∃ x, read A rs k = some x) hi
  intro k r hr ih
  rw [read_eq A ht hr]
  cases r with
  | src a => exact ⟨A.src a, rfl⟩
  | un a j =>
    obtain ⟨x, hx⟩ := ih j (by simp [Row.refs])
    exact ⟨A.un a x, by simp [Row.eval, hx]⟩
  | bin a j m =>
    obtain ⟨x, hx⟩ := ih j (by simp [Row.refs])
    obtain ⟨y, hy⟩ := ih m (by simp [Row.refs])
    exact ⟨A.bin a x y, by simp [Row.eval, hx, hy]⟩

theorem read_outside (A : Alg l V) {rs : List (Row l)}
    {i : Nat} (hi : rs.length ≤ i) : read A rs i = none := by
  unfold read
  rw [List.getElem?_eq_none (by rwa [values_length])]
  rfl

namespace Expr

/-- Postorder emission into an existing arithmetic DAG. The port map is
fixed while the row list grows; references never emit an alias row. -/
def flatten (e : Expr l) (ρ : Nat → Option Nat) (rs : List (Row l)) :
    List (Row l) × Nat :=
  match e with
  | .port p => (rs, (ρ p).getD 0)
  | .src a => (rs ++ [.src a], rs.length)
  | .un a u =>
    let t := u.flatten ρ rs
    (t.1 ++ [.un a t.2], t.1.length)
  | .bin a u w =>
    let t := u.flatten ρ rs
    let s := w.flatten ρ t.1
    (s.1 ++ [.bin a t.2 s.2], s.1.length)

variable (e : Expr l) (ρ : Nat → Option Nat) (rs : List (Row l))

theorem flatten_length : (e.flatten ρ rs).1.length = rs.length + e.size := by
  induction e generalizing rs <;> simp [flatten, size, *, Nat.add_assoc]

theorem flatten_prefix : rs <+: (e.flatten ρ rs).1 := by
  induction e generalizing rs with
  | port p => exact ⟨[], List.append_nil rs⟩
  | src a => exact ⟨[.src a], rfl⟩
  | un a u ih =>
    exact (ih rs).trans ⟨[.un a (u.flatten ρ rs).2], rfl⟩
  | bin a u w ihu ihw =>
    let t := u.flatten ρ rs
    exact ((ihu rs).trans (ihw t.1)).trans ⟨[.bin a t.2 (w.flatten ρ t.1).2], rfl⟩

theorem flatten_row {i : Nat} (hi : i < rs.length) : (e.flatten ρ rs).1[i]? = rs[i]? := by
  obtain ⟨us, hus⟩ := e.flatten_prefix ρ rs
  rw [← hus, List.getElem?_append_left hi]

theorem flatten_old (A : Alg l V) {i : Nat} (hi : i < rs.length) :
    read A (e.flatten ρ rs).1 i = read A rs i :=
  read_prefix A (e.flatten_prefix ρ rs) hi

theorem flatten_lt (hp : ∀ p ∈ e.refs, ∃ i, ρ p = some i ∧ i < rs.length) :
    (e.flatten ρ rs).2 < (e.flatten ρ rs).1.length := by
  cases e with
  | port p =>
    obtain ⟨i, hρ, hi⟩ := hp p (by simp [refs])
    simpa [flatten, hρ] using hi
  | src | un | bin => simp [flatten]

theorem flatten_topo (ht : Topo rs)
    (hp : ∀ p ∈ e.refs, ∃ i, ρ p = some i ∧ i < rs.length) :
    Topo (e.flatten ρ rs).1 ∧ (e.flatten ρ rs).2 < (e.flatten ρ rs).1.length := by
  refine ⟨?_, e.flatten_lt ρ rs hp⟩
  induction e generalizing rs with
  | port => exact ht
  | src a => exact ht.snoc (.src a) (by simp [Row.refs])
  | un a u ih =>
    have hi := u.flatten_lt ρ rs hp
    exact (ih rs ht hp).snoc (.un a (u.flatten ρ rs).2) (by simpa [Row.refs] using hi)
  | bin a u w ihu ihw =>
    simp only [refs, List.forall_mem_append] at hp
    let t := u.flatten ρ rs
    have hw : ∀ p ∈ w.refs, ∃ i, ρ p = some i ∧ i < t.1.length := by
      intro p h
      obtain ⟨i, hi, hb⟩ := hp.2 p h
      exact ⟨i, hi, Nat.lt_of_lt_of_le hb (u.flatten_prefix ρ rs).length_le⟩
    have hs := ihw t.1 (ihu rs ht hp.1) hw
    have hi := Nat.lt_of_lt_of_le (u.flatten_lt ρ rs hp.1) (w.flatten_prefix ρ t.1).length_le
    have hj := w.flatten_lt ρ t.1 hw
    exact hs.snoc (.bin a t.2 (w.flatten ρ t.1).2) (by simpa [Row.refs] using And.intro hi hj)

private theorem bounds {e : Expr l} {ρ : Nat → Option Nat} {rs : List (Row l)}
    {A : Alg l V} {v : Nat → Option V}
    (hp : ∀ p ∈ e.refs, ∃ i, ρ p = some i ∧ i < rs.length ∧ read A rs i = v p) :
    ∀ p ∈ e.refs, ∃ i, ρ p = some i ∧ i < rs.length := by
  intro p h
  obtain ⟨i, hi, hb, _⟩ := hp p h
  exact ⟨i, hi, hb⟩

theorem flatten_read (A : Alg l V) (v : Nat → Option V)
    (hp : ∀ p ∈ e.refs, ∃ i, ρ p = some i ∧ i < rs.length ∧ read A rs i = v p) :
    read A (e.flatten ρ rs).1 (e.flatten ρ rs).2 = e.eval A v := by
  induction e generalizing rs with
  | port p =>
    obtain ⟨i, hρ, _, hv⟩ := hp p (by simp [refs])
    simpa [flatten, hρ, eval] using hv
  | src a => exact read_snoc A rs (.src a)
  | un a u ih => simp only [flatten, read_snoc, Row.eval, ih rs hp, eval]
  | bin a u w ihu ihw =>
    simp only [refs, List.forall_mem_append] at hp
    let t := u.flatten ρ rs
    have hi := u.flatten_lt ρ rs (bounds hp.1)
    have hw := ihw t.1 (by
      intro p h
      obtain ⟨i, hρ, hb, hv⟩ := hp.2 p h
      exact ⟨i, hρ, Nat.lt_of_lt_of_le hb (u.flatten_prefix ρ rs).length_le,
        (u.flatten_old ρ rs A hb).trans hv⟩)
    simp only [flatten, read_snoc, Row.eval, eval]
    rw [w.flatten_old ρ t.1 A hi, ihu rs hp.1, hw]

theorem flatten_spec (A : Alg l V) (v : Nat → Option V) (ht : Topo rs)
    (hp : ∀ p ∈ e.refs, ∃ i, ρ p = some i ∧ i < rs.length ∧ read A rs i = v p) :
    Topo (e.flatten ρ rs).1 ∧ (e.flatten ρ rs).2 < (e.flatten ρ rs).1.length ∧
      read A (e.flatten ρ rs).1 (e.flatten ρ rs).2 = e.eval A v := by
  obtain ⟨ht', hi⟩ := e.flatten_topo ρ rs ht (bounds hp)
  exact ⟨ht', hi, e.flatten_read ρ rs A v hp⟩

/-- The same old row can supply both arguments, including when `p = q`. -/
theorem flatten_shared (a : l.Bin) {p q i : Nat} (hp : ρ p = some i) (hq : ρ q = some i) :
    (bin a (port p) (port q)).flatten ρ rs = (rs ++ [.bin a i i], rs.length) := by
  simp [flatten, hp, hq]

end Expr

#print axioms Topo.row_induction
#print axioms read_prefix
#print axioms read_eq
#print axioms read_unique
#print axioms read_some
#print axioms read_outside
#print axioms Expr.flatten_prefix
#print axioms Expr.flatten_row
#print axioms Expr.flatten_length
#print axioms Expr.flatten_old
#print axioms Expr.flatten_topo
#print axioms Expr.flatten_read
#print axioms Expr.flatten_spec
#print axioms Expr.flatten_shared

end CCV.Lift
