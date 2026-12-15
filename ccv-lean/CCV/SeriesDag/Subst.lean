import CCV.SeriesDag.Laws

namespace CCV.SeriesDag
open Sharing Series

def alignBy (B m k : Nat) := outputScale B m - (k*3 + k*B*m)

def substRowB (B m : Nat) (C : Mantissa.Lines) : Build Bus :=
  let W := width B m
  seqB (parB (B+1) (pushN W) fun k => pushB W (alignBy B m k) (C k))
    (zsumB W (B+1))

def substRowN (B m : Nat) := (B+1) * pushN (width B m) + zsumN (width B m) (B+1)
def substN (B m : Nat) := m * substRowN B m
def substD (B m : Nat) := pushD + zsumD (width B m) (B+1)

def substB (B m : Nat) (C : Matrix) : Build Mantissa.Lines :=
  parB m (substRowN B m) (fun i => substRowB B m (C i))

variable {v : Trace} {ρ : Env} {b d m B : Nat} {C : Matrix} {g : Nat → Row} {w : IVec}

theorem substRow_spec (alu : Alu) (trees : Trees) {a : Mantissa.Lines} {x : IVec}
    (h : ∀ k, k < B+1 → Z v ρ b d (width B m) (a k) (x k))
    (hf : SumFits (width B m) (B+1) (isubst B m x)) :
    Spec v b (substRowB B m a) (substRowN B m) (fun r =>
      Z v ρ (b+substRowN B m) (d+substD B m) (width B m) r (isum (B+1) (isubst B m x))) := by
  dsimp only [substRowB, substRowN, substD]
  rw [← Nat.add_assoc b, ← Nat.add_assoc d]
  refine Spec.seq (parZ (ρ := ρ) (W := width B m) (d := d+pushD) (u := isubst B m x) ?_) ?_
  · intro k hk
    exact alu.shl (alignBy B m k) (width_pos B m)
      ((h k hk).mono (Nat.le_add_right _ _) (Nat.le_refl _)) (hf.term hk)
  · exact fun _ ha => trees.sum (width_pos B m) ha hf.total

theorem subst_spec (alu : Alu) (trees : Trees) (ho : NoOverflow B m g w)
    (hc : ZMat v ρ b d (width B m) m (B+1) C (itable B m g w B)) :
    Spec v b (substB B m C) (substN B m) (fun r => ∀ i, i < m →
      Z v ρ (b+substN B m) (d+substD B m) (width B m) (r i) (ievaluate B m g w i)) := by
  apply parZ (u := ievaluate B m g w)
  intro i hi
  exact substRow_spec alu trees
    (fun k hk => (hc i hi k hk).mono (Nat.le_add_right _ _) (Nat.le_refl d)) (ho.substitution i hi)

#print axioms substRow_spec
#print axioms subst_spec

end CCV.SeriesDag
