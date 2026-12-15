import CCV.Congruence.Core

namespace CCV.Congruence

open CCV.Ball CCV.Spin CCV.Model CCV.Lift CCV.Lift.Mixed

variable {n : Nat} {V : Type} [Space V] {R : Rep n V}
  {rs : List (Row (lang n))} {ρ : Nat → Option Nat}

private theorem unit_snoc (hr : UnitRows R rs) (r : Row (lang n)) (ok : RowOK r)
    {A : Mat n} (ha : UnitBound R A) (he : r.eval (unitAlg R) (read (unitAlg R) rs) = some A) :
    UnitRows R (rs ++ [r]) ∧ rs.length < (rs ++ [r]).length ∧
      read (unitAlg R) (rs ++ [r]) rs.length = some A := by
  have hv := (read_snoc (unitAlg R) rs r).trans he
  refine ⟨?_, by simp, hv⟩
  intro i row hi
  by_cases h : i < rs.length
  · rw [List.getElem?_append_left h] at hi
    rw [read_snoc_old (unitAlg R) r h]
    exact hr i row hi
  · have hb := (List.getElem?_eq_some_iff.mp hi).1
    simp only [List.length_append, List.length_singleton] at hb
    have eq : i = rs.length := Nat.le_antisymm (Nat.le_of_lt_succ hb) (Nat.le_of_not_lt h)
    subst i
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hi
    cases Option.some.inj hi
    exact ⟨ok, A, hv, ha⟩

/-- A port aliases an old address. Every operation emits a row, with its
    actual forward-sweep value given by the local derivation. -/
theorem UnitExpr.flatten {e : Expr (lang n)} {A : Mat n} (h : UnitExpr R e A)
    (hr : UnitRows R rs) (hp : Inputs (unitAlg R) ρ rs (fun _ => some (scalar 1)) e.refs) :
    UnitRows R (e.flatten ρ rs).1 ∧ (e.flatten ρ rs).2 < (e.flatten ρ rs).1.length ∧
      read (unitAlg R) (e.flatten ρ rs).1 (e.flatten ρ rs).2 = some A := by
  induction h generalizing rs with
  | port p =>
    obtain ⟨i, hi, hb, hv⟩ := hp p (.head _)
    rw [Expr.flatten, hi]
    exact ⟨hr, hb, hv⟩
  | src a ha => exact unit_snoc hr (.src a) trivial ha rfl
  | @un a e A _ ok ha ih =>
    obtain ⟨hr', _, he⟩ := ih hr hp
    refine unit_snoc hr' (.un a (e.flatten ρ rs).2) ok ha ?_
    simp only [Row.eval.eq_def, he, Option.map_some]
  | @bin a e f A B _ _ ok ha left right =>
    let t := e.flatten ρ rs
    have hl : Inputs (unitAlg R) ρ rs (fun _ => some (scalar 1)) e.refs :=
      fun p h => hp p (List.mem_append.mpr (.inl h))
    have hf : Inputs (unitAlg R) ρ rs (fun _ => some (scalar 1)) f.refs :=
      fun p h => hp p (List.mem_append.mpr (.inr h))
    obtain ⟨ht, hb, he⟩ := left hr hl
    obtain ⟨hs, _, hw⟩ := right ht (hf.extend (e.flatten_prefix ρ rs))
    refine unit_snoc hs (.bin a t.2 (f.flatten ρ t.1).2) ok ha ?_
    simp only [Row.eval.eq_def]
    rw [f.flatten_old ρ t.1 (unitAlg R) hb, he, hw]
    rfl

private theorem unit_appendOne {α : Type} {e : Option (Expr (lang n))} {z : Option α}
    (h : UnitOutput R e) (shape : e.isSome = z.isSome) (hr : UnitRows R rs)
    (hp : Inputs (unitAlg R) ρ rs (fun _ => some (scalar 1)) (e.elim [] Expr.refs)) :
    UnitRows R (appendOne e ρ rs).1 ∧ Located (unitAlg R) (appendOne e ρ rs).1 z
      (appendOne e ρ rs).2 (z.map fun _ => scalar 1) := by
  cases e <;> cases z <;> try contradiction
  · exact ⟨hr, rfl, (fun _ h => by cases h), rfl⟩
  · obtain ⟨hr', hb, hv⟩ := UnitExpr.flatten h hr hp
    refine ⟨hr', rfl, ?_, hv⟩
    intro i hi
    cases Option.some.inj hi
    exact hb

/-- The second output uses the original port map, while its rows follow
    the first output. Both addresses are located in the final block. -/
theorem unit_block {α : Type} {b : Block (lang n)} {z : Pair α}
    (h : UnitOutput R b.1 ∧ UnitOutput R b.2)
    (shape : b.1.isSome = z.1.isSome ∧ b.2.isSome = z.2.isSome)
    (hr : UnitRows R rs) (hp : Inputs (unitAlg R) ρ rs (fun _ => some (scalar 1)) b.refs) :
    UnitRows R (b.flatten ρ rs).1 ∧
    Located (unitAlg R) (b.flatten ρ rs).1 z.1 (b.flatten ρ rs).2.1 (z.1.map fun _ => scalar 1) ∧
    Located (unitAlg R) (b.flatten ρ rs).1 z.2 (b.flatten ρ rs).2.2 (z.2.map fun _ => scalar 1) := by
  have hl : Inputs (unitAlg R) ρ rs (fun _ => some (scalar 1)) (b.1.elim [] Expr.refs) :=
    fun p h => hp p (List.mem_append.mpr (.inl h))
  have hw : Inputs (unitAlg R) ρ rs (fun _ => some (scalar 1)) (b.2.elim [] Expr.refs) :=
    fun p h => hp p (List.mem_append.mpr (.inr h))
  obtain ⟨ht, left⟩ := unit_appendOne h.1 shape.1 hr hl
  obtain ⟨hs, right⟩ := unit_appendOne h.2 shape.2 ht (hw.extend (appendOne_prefix b.1 ρ rs))
  exact ⟨hs, left.extend (appendOne_prefix b.2 ρ _), right⟩

theorem unit_trace (R : Rep n V) (hl : LocalUnit R) {x : Nat → Bool} {gs : List (Gate n)}
    {s : Store (Val n)} (h : (mixed n x).Trace gs s) :
    UnitRows R (net x gs).rows ∧ ∀ p, Located (unitAlg R) (net x gs).rows (s.out p)
      ((net x gs).ports.out p) ((s.out p).map fun _ => scalar 1) := by
  induction h with
  | empty =>
    refine ⟨?_, fun _ => ⟨rfl, (fun _ e => by cases e), rfl⟩⟩
    change UnitRows R []
    simp [UnitRows]
  | @snoc pre u g z tr ev ih =>
    let prev := net x pre
    have hp : Inputs (unitAlg R) prev.ports.out prev.rows (fun _ => some (scalar 1))
        (emit x g).refs := by
      intro p he
      obtain ⟨a, ha⟩ := (ev.live p ((template n x).scope g p he)).1
      have loc := ih.2 p
      rw [ha] at loc
      exact loc.address rfl
    obtain ⟨hr, left, right⟩ := unit_block (hl x g u.out z ev.result)
      ((template n x).shape g u.out z ev.result) ih.1 hp
    rw [net, compile_snoc]
    refine ⟨hr, ?_⟩
    intro p
    simp only [Net.append, Store.push, compile_time, tr.time]
    split
    · exact left
    · split
      · exact right
      · exact (ih.2 p).extend ((emit x g).flatten_prefix prev.ports.out prev.rows)

theorem unit_rows (R : Rep n V) (hl : LocalUnit R) {x : Nat → Bool} {gs : List (Gate n)}
    {s : Store (Val n)} (h : run x gs = some s) : UnitRows R (net x gs).rows :=
  (unit_trace R hl (run_iff_trace.mp h)).1

#print axioms UnitExpr.flatten
#print axioms unit_block
#print axioms unit_trace
#print axioms unit_rows

end CCV.Congruence
