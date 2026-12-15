import CCV.MixedCoefficients.Ports

namespace CCV.MixedInvRoute
open Sharing MixedClear MixedCoefficients

/-- With no records, the input length need not bound the ambient dimension.
    Only two gates are needed, even for an arbitrarily wide port. -/
def emptyB : Build Port :=
  seqB (treeLitB false) fun z =>
  seqB (treeLitB true) fun o => pureB ⟨fun _ => z, treeUnit z o 0⟩

theorem empty_size (s : Nat) : (emptyB s).size = 2 := rfl

def emptyOut (s : Nat) : Port := ⟨fun _ => s, treeUnit s (s+1) 0⟩

theorem empty_out (s : Nat) : (emptyB s).out = emptyOut s := rfl

theorem empty_spec {v : Trace} {ρ : Env} {s d B : Nat} :
    Spec v s emptyB 2 (fun o => Entry v ρ (s+2) d B o fzero) := by
  refine Spec.seq (m := 1) (treeLitB_spec (ρ := ρ) false) ?_
  intro z hz
  refine Spec.seq (m := 0) (treeLitB_spec (ρ := ρ) true) ?_
  intro o ho
  have hz' := hz.mono (Nat.le_succ (s+1)) (Nat.zero_le d)
  have ho' := ho.mono (Nat.le_refl _) (Nat.zero_le d)
  have hu : U v ρ (s+2) d (B+2) (fun _ => z) 0 := by
    refine ⟨fun _ => .lit false, fun _ _ => hz', ?_⟩
    suffices ∀ n, Words.val ρ n (fun _ => .lit false) = 0 from this _
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp [Words.val, Words.Expr.eval, ih]
  refine Spec.pure ⟨Ports.signed hu (Nat.zero_le _), ⟨_,treeUnit_rep (B+2) 0 hz' ho',?_⟩,
    Nat.zero_lt_one⟩
  rw [Words.Wire.unit_val, ite_eq_left (Nat.succ_pos _), Nat.pow_zero]
  rfl

#print axioms empty_spec
#print axioms empty_out

end CCV.MixedInvRoute
