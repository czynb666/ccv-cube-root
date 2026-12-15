import CCV.Lift.Compile

namespace CCV.Lift

open CCV.Model

variable {l : Lang} {γ α V : Type} {K : Kernel γ α} {emit : γ → Block l}
  {gs : List γ} {s : Store α} {A : Alg l V}

/-- Distinct live logical wires own distinct row addresses. Historical
names, and individual arithmetic operands inside one block, may alias. -/
def Owners (t : Store Nat) : Prop :=
  ∀ p q i, p ∉ t.used → q ∉ t.used → t.out p = some i → t.out q = some i → p = q

def Creates (u : Option (Expr l)) : Prop := ∀ e, u = some e → 0 < e.size

/-- Either each occupied side emits a fresh last row, or the sole output
is an alias of one consumed input. -/
def Allocates (K : Kernel γ α) (emit : γ → Block l) : Prop :=
  ∀ g, (Creates (emit g).1 ∧ Creates (emit g).2) ∨
    ∃ p ∈ K.refs g, emit g = (some (.port p), none)

theorem Creates.floor {e : Option (Expr l)} (h : Creates e) (ρ : Nat → Option Nat)
    (rs : List (Row l)) {i : Nat} (hi : (appendOne e ρ rs).2 = some i) : rs.length ≤ i := by
  cases e with
  | none => cases hi
  | some u =>
    have pos := h u rfl
    cases Option.some.inj hi
    cases u with
    | port => cases pos
    | src => exact Nat.le_refl _
    | un a u => exact (u.flatten_prefix ρ rs).length_le
    | bin a u w => exact ((u.flatten_prefix ρ rs).trans (w.flatten_prefix ρ _)).length_le

theorem Owners.push {t : Store Nat} (ho : Owners t) (ps : List Nat) (z : Pair Nat)
    (sep : ∀ i, z.1 = some i → z.2 ≠ some i)
    (apart : ∀ p i, p ∉ t.used ++ ps → t.out p = some i → z.1 ≠ some i ∧ z.2 ≠ some i) :
    Owners (t.push ps z) := by
  intro p q i hp hq ep eq
  simp only [Store.push] at hp hq ep eq
  have old : t.out p = some i → t.out q = some i → p = q :=
    ho p q i (fun h => hp (List.mem_append.mpr (.inl h)))
      (fun h => hq (List.mem_append.mpr (.inl h)))
  have pa := apart p i hp
  have qa := apart q i hq
  have both := sep i
  split at ep <;> split at eq <;> grind

theorem Owners.append {n : Net l} (ho : Owners n.ports) (ps : List Nat) (b : Block l)
    (bound : ∀ p i, n.ports.out p = some i → i < n.rows.length)
    (present : ∀ p ∈ ps, n.ports.Live p)
    (alloc : (Creates b.1 ∧ Creates b.2) ∨ ∃ p ∈ ps, b = (some (.port p), none)) :
    Owners (n.append ps b).ports := by
  apply ho.push ps (b.flatten n.ports.out n.rows).2
  · intro i hl hr
    rcases alloc with ⟨cl, cr⟩ | ⟨p, _, rfl⟩
    · have hlo := cr.floor n.ports.out (appendOne b.1 n.ports.out n.rows).1 hr
      cases he : b.1 with
      | none => simp [Block.flatten, he, appendOne] at hl
      | some e =>
        simp only [Block.flatten, he, appendOne, Option.some.injEq] at hl
        rw [he] at hlo
        change (e.flatten n.ports.out n.rows).1.length ≤ i at hlo
        have ee := cl e he
        cases e with
        | port => cases ee
        | src | un | bin => simp only [Expr.flatten, List.length_append,
            List.length_singleton] at hlo hl; omega
    · cases hr
  · intro p i hp hi
    rcases alloc with ⟨cl, cr⟩ | ⟨q, hq, rfl⟩
    · have lt := bound p i hi
      refine ⟨fun h => Nat.not_le.mpr lt (cl.floor _ _ h), ?_⟩
      intro h
      exact Nat.not_le.mpr lt (Nat.le_trans (appendOne_prefix b.1 n.ports.out n.rows).length_le
        (cr.floor _ _ h))
    · obtain ⟨⟨j, hj⟩, hfree⟩ := present q hq
      refine ⟨?_, fun h => by cases h⟩
      intro hc
      simp only [Block.flatten, appendOne, Expr.flatten, hj, Option.getD_some,
        Option.some.injEq] at hc
      have ne : p ≠ q := fun e => hp (List.mem_append.mpr (.inr (e ▸ hq)))
      -- Here q is live at the instant of consumption, not merely archived.
      subst j
      exact ne (ho p q i (fun h => hp (List.mem_append.mpr (.inl h))) hfree hi hj)

theorem compile_owners (A : Alg l V) (h : K.Trace gs s) (scope : Scoped K emit)
    (shape : Matches K emit) (alloc : Allocates K emit) :
    Owners (compile K.refs emit gs).ports := by
  induction h with
  | empty => intro _ _ _ _ _ e; cases e
  | @snoc pre u g z tr e ih =>
    rw [compile_snoc]
    have hc := compile_correct A tr scope shape
    exact ih.append _ _ (fun p => (hc.port p).bound)
      (fun p hp => (hc.live p).mpr (e.live p hp)) (alloc g)

theorem Compiled.addresses (h : Compiled K emit A gs s) :
    (compile K.refs emit gs).ports.Valid ∧ (compile K.refs emit gs).ports.used = s.used := by
  have used := (compile_used K.refs emit gs).trans h.trace.used.symm
  refine ⟨⟨?_, ?_, by rw [used]; exact h.trace.valid.linear⟩, used⟩
  · intro p i hi
    have eq := (h.port p).shape
    rw [hi] at eq
    rw [compile_time, ← h.trace.time]
    cases hs : s.out p with
    | none => simp [hs] at eq
    | some a => exact h.trace.valid.bound p a hs
  · intro p hp
    rw [used] at hp
    obtain ⟨a, ha⟩ := h.trace.valid.usedOut p hp
    obtain ⟨i, hi, _⟩ := (h.port p).address ha
    exact ⟨i, hi⟩

#print axioms compile_owners
#print axioms Compiled.addresses

end CCV.Lift
