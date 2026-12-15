import CCV.MixedSchedule.ReadoutGates
import CCV.Encoding.TreeFold

namespace CCV.MixedSchedule.Readout

open Words Model

variable {n a P d : Nat} {t : Tests n Expr} {ρ : Nat → Bool}

private def first (b : Tests n Bool) (i : Fin n) : Prop :=
  b.q i = true ∧ ∀ j : Fin n, j.val < i.val → b.q j = false

private theorem first_iff {b : Tests n Bool} {i : Fin n} (hi : first b i) (j : Fin n) :
    first b j ↔ j = i := by
  refine ⟨fun hj => ?_, fun e => e.symm ▸ hi⟩
  apply Fin.ext
  rcases Nat.lt_trichotomy i.val j.val with h | h | h
  · have := hj.2 i h; rw [hi.1] at this; contradiction
  · exact h.symm
  · have := hi.2 j h; rw [hj.1] at this; contradiction

private theorem scan_cases (b : Tests n Bool) (is : List (Fin n))
    (hs : is.Pairwise (fun i j => i.val < j.val)) :
    ((∀ i ∈ is, b.q i = false) ∧ scan b is = .top) ∨
    ∃ i ∈ is, b.q i = true ∧ (∀ j ∈ is, j.val < i.val → b.q j = false) ∧
      scan b is = (if b.p i then .bot else .atom i) := by
  induction is with
  | nil => exact .inl ⟨by simp, rfl⟩
  | cons i is ih =>
    obtain ⟨lt, hs⟩ := List.pairwise_cons.mp hs
    rw [scan]
    cases he : b.q i with
    | true =>
      refine .inr ⟨i, .head _, he, ?_, rfl⟩
      intro j hj hji
      rcases List.mem_cons.mp hj with rfl | hj
      · omega
      · have := lt j hj; omega
    | false =>
      rw [ite_eq_right (by decide : ¬ false = true)]
      rcases ih hs with ⟨h, e⟩ | ⟨j, hj, hq, pre, e⟩
      · exact .inl ⟨by simpa only [List.forall_mem_cons] using And.intro he h, e⟩
      · refine .inr ⟨j, .tail _ hj, hq, ?_, e⟩
        intro k hk hkj
        rcases List.mem_cons.mp hk with rfl | hk
        · exact he
        · exact pre _ hk hkj

private theorem scan_iff (b : Tests n Bool) (u : Plane n) :
    scan b (List.finRange n) = u ↔ match u with
      | .top => ∀ i, b.q i = false
      | .bot => ∃ i, first b i ∧ b.p i = true
      | .atom i => first b i ∧ b.p i = false := by
  have hs : (List.finRange n).Pairwise (fun i j => i.val < j.val) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [List.getElem_finRange, List.getElem_finRange]
    exact hij
  rcases scan_cases b _ hs with ⟨h, e⟩ | ⟨i, _, hi, pre, e⟩
  · have no (i : Fin n) := h i (List.mem_finRange i)
    cases u <;> simp [e, first, no]
  · have h : first b i := ⟨hi, fun j => pre j (List.mem_finRange j)⟩
    have no : ¬ ∀ j, b.q j = false := fun h => Bool.noConfusion (hi.symm.trans (h i))
    cases u with
    | top => cases hp : b.p i <;> simp [e, hp, no]
    | bot => cases hp : b.p i <;> simp [e, hp, first_iff h]
    | atom j =>
      by_cases hj : j = i
      · subst j; cases hp : b.p i <;> simp [e, hp, h]
      · cases hp : b.p i <;> simp [e, hp, first_iff h, hj, Ne.symm hj]

private def anyBit (f : Fin n → Expr) : Expr :=
  Encoding.anyTree n (fun i => if h : i < n then f ⟨i,h⟩ else .lit false)

private theorem eval_any (f : Fin n → Expr) :
    (anyBit f).eval ρ = true ↔ ∃ i, (f i).eval ρ = true := by
  rw [anyBit, Encoding.eval_anyTree]
  constructor
  · rintro ⟨i, hi, h⟩
    rw [dite_eq_left hi] at h
    exact ⟨⟨i,hi⟩, h⟩
  · rintro ⟨i,h⟩
    exact ⟨i.val, i.isLt, by rw [dite_eq_left i.isLt]; exact h⟩

private theorem depth_any {f : Fin n → Expr} (hf : ∀ i, (f i).depth ≤ d) :
    (anyBit f).depth ≤ d + Series.rounds n := by
  apply Encoding.depth_anyTree_of_le (Series.rounds_cover n)
  intro i hi
  rw [dite_eq_left hi]; exact hf _

private def winner (t : Tests n Expr) (i : Fin n) : Expr :=
  .and (t.q i) (.not (anyBit (fun j => if j.val < i.val then t.q j else .lit false)))

private theorem eval_winner (i : Fin n) :
    (winner t i).eval ρ = true ↔ first (t.eval ρ) i := by
  rw [winner, Expr.eval, Bool.and_eq_true, Expr.eval, Bool.not_eq_true', ← Bool.not_eq_true,
    eval_any]
  refine and_congr Iff.rfl ⟨?_, ?_⟩
  · intro h j hj
    exact Bool.eq_false_iff.mpr (fun e => h ⟨j, by rw [ite_eq_left hj]; exact e⟩)
  · rintro h ⟨j, hj⟩
    split at hj
    next lt => exact Bool.noConfusion (hj.symm.trans (h j lt))
    next => contradiction

private theorem depth_winner (ht : t.bounded d) (i : Fin n) :
    (winner t i).depth ≤ d + Series.rounds n + 2 := by
  have e : ∀ j : Fin n, (if j.val < i.val then t.q j else Expr.lit false).depth ≤ d := by
    intro j; split
    · exact ht.2.2 _
    · exact Nat.zero_le _
  have he := depth_any e
  have := ht.2.2 i
  rw [winner, Expr.depth, Expr.depth]; omega

/-- One output per possible value. All prefixes are tested in parallel, so
    priority still agrees with `scan` when several Q comparisons succeed. -/
def line (t : Tests n Expr) : Kind → Val n → Expr
  | .bit, .bit false => t.bit
  | .bit, .bit true => .not t.bit
  | .plane, .plane .top => .not (anyBit t.q)
  | .plane, .plane .bot => anyBit (fun i => .and (winner t i) (t.p i))
  | .plane, .plane (.atom i) => .and (winner t i) (.not (t.p i))
  | _, _ => .lit false

theorem line_eval (t : Tests n Expr) (ρ : Nat → Bool) (k : Kind) (u : Val n) :
    (line t k u).eval ρ = true ↔ select (t.eval ρ) k = u := by
  cases k <;> rcases u with (_ | _) | (_ | i | _) <;>
    simp only [line, select, Val.bit.injEq, Val.plane.injEq, scan_iff, eval_any,
      Expr.eval, Bool.and_eq_true, eval_winner] <;>
    simp [Tests.eval]
  rw [← Bool.not_eq_true, eval_any]
  simp

theorem line_depth (ht : t.bounded d) (k : Kind) (u : Val n) :
    (line t k u).depth ≤ d + 2*Series.rounds n + 3 := by
  have hb := ht.1
  have hq := depth_any ht.2.2
  have hp : (anyBit (fun i => (winner t i).and (t.p i))).depth ≤
      d + Series.rounds n + 3 + Series.rounds n := by
    apply depth_any
    intro i
    have := ht.2.1 i
    have := depth_winner ht i
    rw [Expr.depth]; omega
  cases k <;> rcases u with (_ | _) | (_ | i | _) <;> simp only [line, Expr.depth] <;>
    first | omega | have := depth_winner ht i; have := ht.2.1 i; omega

def output (P : Nat) (addr : Address (a+1)) := line (gates P addr)

theorem output_eval {addr : Address (a+1)} {v : Cell P (a+1)} (hv : Inputs addr ρ v)
    (k : Kind) (u : Val (a+1)) :
    (output P addr k u).eval ρ = true ↔ readout k v = u := by
  rw [output, line_eval, select_gates hv]

theorem output_depth (P : Nat) (addr : Address (a+1)) (k : Kind) (u : Val (a+1)) :
    (output P addr k u).depth ≤ latency P (a+1) 8 + 2*Series.rounds (a+1) + 4 :=
  Nat.le_trans (line_depth (gates_depth P addr) k u) (by omega)

#print axioms line_eval
#print axioms output_eval
#print axioms output_depth

end CCV.MixedSchedule.Readout
