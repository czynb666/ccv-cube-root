import CCV.Pressure.Geometry
import CCV.Pressure.MixedRows
import CCV.Pressure.Scale

namespace CCV.Pressure

open Lean.Grind
open Model (BGate bRun)

/-- All loads precede all comparisons. Idle wires, including the whole
small-scale tree, require no operation between initialization and use. -/
theorem network_form (d : Nat) :
    ∃ tail : List BGate, gates d = (List.ofFn (fun i : Wire d => i.val)).map BGate.input ++ tail ∧
      tail.length = size d ∧ ∀ b ∈ tail, ∃ p q, b = .cmp p q := by
  obtain ⟨tail,h⟩ := Model.Named.compile_prefix Fin.val [] (network d)
  rw [List.nil_append] at h
  change gates d = ((List.ofFn (fun i : Wire d => i.val)).map BGate.input ++ []) ++ tail at h
  rw [List.append_nil] at h
  have hl := gates_length d
  rw [h,List.length_append,List.length_map,List.length_ofFn] at hl
  have len : tail.length = size d := Nat.add_left_cancel hl
  have count := gates_count d
  rw [h,List.countP_append,List.countP_map] at count
  have zero (is : List Nat) : is.countP (BGate.isCmp ∘ BGate.input) = 0 := by
    induction is <;> simp_all only [List.countP_nil, List.countP_cons, Function.comp_apply,
      BGate.isCmp, Bool.false_eq_true, ite_false, Nat.add_zero]
  rw [zero, Nat.zero_add, ← len] at count
  refine ⟨tail,h,len,?_⟩
  intro b hb
  have cmp := List.countP_eq_length.mp count b hb
  cases b <;> simp [BGate.isCmp] at cmp ⊢

/-- The order of the quantifiers is essential: no choices depend on the
arithmetic representation, ambient field, matrix dimension or scale. -/
theorem fixed_network (d : Nat) (hd : 2 ≤ d) :
    ∃ (cs : List (Fin (2*d+17) × Fin (2*d+17))) (i : Fin (2*d+17)),
      cs.length = 16 + ((List.range d).map (fun j => (j+1)^2)).sum ∧
      (∀ p ∈ cs, p.1 ≠ p.2) ∧
      (Model.Named.compile Fin.val cs).countP BGate.isCmp = cs.length ∧
      (∃ s, bRun (fun _ => true) (Model.Named.compile Fin.val cs) = some s ∧
        s.used.Nodup ∧ Model.Named.port cs i ∉ s.used ∧ s.out (Model.Named.port cs i) = some true) ∧
      (∀ N, run (Matrix.plane N) (fun _ => .top) cs i = .top) ∧
      ∀ (K : Type) [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K]
        [OrderedRing K] (R : K), 1 < R → R ≤ 2^(d-1) →
          (0 < run (scalar R) (fun _ => R) cs i ∧ run (scalar R) (fun _ => R) cs i < 1) ∧
          Matrix.BooleanFailure (run (Matrix.boolean R) (fun _ => R) cs i) ∧
          ∀ n, Matrix.PlaneFailure (run (Matrix.ops n R) (fun _ => Matrix.seed R (Matrix.eye n 1)) cs i) := by
  obtain ⟨s,hs,_,hn,hp,hv⟩ := boolean_execution d
  refine ⟨network d,target d,network_length d,distinct d,
    (gates_count d).trans (network_length d).symm,⟨s,hs,hn,hp,hv⟩,
    fun N => congrFun (Matrix.all_top N _) _,?_⟩
  intro K _ _ _ _ _ _ R h cap
  exact exact_failure hd h cap

#print axioms network_form
#print axioms fixed_network
#print axioms prop_pressure
#print axioms compiled_failure
#print axioms row_failure
#print axioms log_pressure
#print axioms stage_pressure
#print axioms fixed_factor_pressure
#print axioms nine_eighths_pressure

end CCV.Pressure
