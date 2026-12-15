import CCV.Lift.Flatten

namespace CCV.Lift

variable {l : Lang} {V α β : Type} {A : Alg l V} {rs ts : List (Row l)}
  {ρ : Nat → Option Nat} {v : Nat → Option V}

/-- The two sides may read the same external address. Neither sees an
external address for the other side of this record. -/
def appendOne (e : Option (Expr l)) (ρ : Nat → Option Nat) (rs : List (Row l)) :
    List (Row l) × Option Nat :=
  match e with
  | none => (rs, none)
  | some u => let t := u.flatten ρ rs; (t.1, some t.2)

def Block.flatten (b : Block l) (ρ : Nat → Option Nat) (rs : List (Row l)) :
    List (Row l) × Pair Nat :=
  let left := appendOne b.1 ρ rs
  let right := appendOne b.2 ρ left.1
  (right.1, left.2, right.2)

theorem appendOne_length (e : Option (Expr l)) (ρ : Nat → Option Nat) (rs : List (Row l)) :
    (appendOne e ρ rs).1.length = rs.length + e.elim 0 Expr.size := by
  cases e with
  | none => rfl
  | some u => exact u.flatten_length ρ rs

theorem appendOne_prefix (e : Option (Expr l)) (ρ : Nat → Option Nat) (rs : List (Row l)) :
    rs <+: (appendOne e ρ rs).1 := by
  cases e with
  | none => exact ⟨[], by simp [appendOne]⟩
  | some u => exact u.flatten_prefix ρ rs

theorem Block.flatten_length (b : Block l) (ρ : Nat → Option Nat) (rs : List (Row l)) :
    (b.flatten ρ rs).1.length = rs.length + b.size := by
  simp only [flatten, size, appendOne_length, Nat.add_assoc]

theorem Block.flatten_prefix (b : Block l) (ρ : Nat → Option Nat) (rs : List (Row l)) :
    rs <+: (b.flatten ρ rs).1 :=
  (appendOne_prefix b.1 ρ rs).trans (appendOne_prefix b.2 ρ _)

/-- Occupancy is separately checked, so a failed lookup cannot represent
a correctly compiled empty output. -/
structure Located (A : Alg l V) (rs : List (Row l)) (x : Option α) (addr : Option Nat)
    (value : Option V) : Prop where
  shape : addr.isSome = x.isSome
  bound : ∀ i, addr = some i → i < rs.length
  result : addr.bind (read A rs) = value

variable {x : Option α} {addr : Option Nat} {value : Option V}

theorem Located.relabel (h : Located A rs x addr value) {y : Option β}
    (eq : x.isSome = y.isSome) : Located A rs y addr value :=
  ⟨h.shape.trans eq, h.bound, h.result⟩

theorem Located.extend (h : Located A rs x addr value) (ext : rs <+: ts) :
    Located A ts x addr value := by
  refine ⟨h.shape, fun i hi => Nat.lt_of_lt_of_le (h.bound i hi) ext.length_le, ?_⟩
  rw [← h.result]
  cases ha : addr with
  | none => rfl
  | some i => exact read_prefix A ext (h.bound i ha)

theorem Located.address (h : Located A rs x addr value) {a : α} (ha : x = some a) :
    ∃ i, addr = some i ∧ i < rs.length ∧ read A rs i = value := by
  cases hi : addr with
  | none => have := h.shape; simp [hi, ha] at this
  | some i => exact ⟨i, rfl, h.bound i hi, by simpa [hi] using h.result⟩

def Inputs (A : Alg l V) (ρ : Nat → Option Nat) (rs : List (Row l))
    (v : Nat → Option V) (ps : List Nat) : Prop :=
  ∀ p ∈ ps, ∃ i, ρ p = some i ∧ i < rs.length ∧ read A rs i = v p

theorem Inputs.extend {ps : List Nat} (h : Inputs A ρ rs v ps) (ext : rs <+: ts) :
    Inputs A ρ ts v ps := by
  intro p hp
  obtain ⟨i, hi, hb, hr⟩ := h p hp
  exact ⟨i, hi, Nat.lt_of_lt_of_le hb ext.length_le, (read_prefix A ext hb).trans hr⟩

theorem appendOne_spec (e : Option (Expr l)) (ht : Topo rs)
    (hp : Inputs A ρ rs v (e.elim [] Expr.refs)) :
    Topo (appendOne e ρ rs).1 ∧
    Located A (appendOne e ρ rs).1 e (appendOne e ρ rs).2 (e.bind fun u => u.eval A v) := by
  cases e with
  | none => exact ⟨ht, rfl, (fun _ h => by cases h), rfl⟩
  | some u =>
    obtain ⟨top, bound, eq⟩ := u.flatten_spec ρ rs A v ht hp
    refine ⟨top, rfl, ?_, eq⟩
    intro i hi
    cases Option.some.inj hi
    exact bound

theorem Block.flatten_spec (b : Block l) (ht : Topo rs) (hp : Inputs A ρ rs v b.refs) :
    Topo (b.flatten ρ rs).1 ∧
    Located A (b.flatten ρ rs).1 b.1 (b.flatten ρ rs).2.1 (b.eval A v).1 ∧
    Located A (b.flatten ρ rs).1 b.2 (b.flatten ρ rs).2.2 (b.eval A v).2 := by
  have hl : Inputs A ρ rs v (b.1.elim [] Expr.refs) :=
    fun p h => hp p (List.mem_append.mpr (.inl h))
  have hr : Inputs A ρ rs v (b.2.elim [] Expr.refs) :=
    fun p h => hp p (List.mem_append.mpr (.inr h))
  obtain ⟨tl, left⟩ := appendOne_spec b.1 ht hl
  obtain ⟨tr, right⟩ := appendOne_spec b.2 tl (hr.extend (appendOne_prefix b.1 ρ rs))
  exact ⟨tr, left.extend (appendOne_prefix b.2 ρ _), right⟩

#print axioms Block.flatten_length
#print axioms Block.flatten_spec

end CCV.Lift
