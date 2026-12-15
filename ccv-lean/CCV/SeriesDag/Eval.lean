import CCV.SeriesDag.EvalDefs
import CCV.SeriesDag.Alu
import CCV.SeriesDag.Trees
import CCV.SeriesDag.Matrix
import CCV.SeriesDag.Table
import CCV.Mantissa.Widths

namespace CCV.SeriesDag
open Sharing Series

def Output (v : Trace) (ρ : Env) (b d B m : Nat) (u : Mantissa.Lines) (y : IVec) : Prop :=
  ∀ i, i < m → Z v ρ b d (width B m) (u i) (y i)

variable {v : Trace} {ρ x : Env} {b d m B base N D : Nat} {p : Pins} {g : Nat → Row}
  {q : Mantissa.Lines} {w : IVec} {desc : Bus} {G : Defect.Net}

theorem eval_spec (ht : Topo m g) (hp : Knows v ρ b d m p g)
    (hq : Mantissa.Codes v ρ b d B m q w) :
    Spec v b (evalB B m p q) (evalN B m) (fun u =>
      Output v ρ (b+evalN B m) (d+evalD B m) B m u (ievaluate B m g w)) := by
  have ho := (verified_codes ht (hq.valid g)).bounded
  rw [evalB, evalN, evalD, ← Nat.add_assoc b, ← Nat.add_assoc (b+geomN B m),
    ← Nat.add_assoc d, ← Nat.add_assoc d]
  refine Spec.seq (geom_spec alu trees ho hp hq) ?_
  intro S hs
  refine Spec.seq (table_spec alu trees ht ho
    (hp.mono (Nat.le_add_right _ _) (Nat.le_add_right _ _)) hs) ?_
  exact fun _ hc => subst_spec alu trees ho hc

/-- An independent prefix producer can read arbitrary earlier gates. Its cost
    and depth are charged at the entry to the arithmetic block. -/
theorem withLayout_spec {prep : Build Pins} (ht : Topo m g)
    (hp : Spec v b prep N (fun p => Knows v ρ (b+N) D m p g))
    (hq : Mantissa.Codes v ρ b d B m q w) :
    Spec v b (seqB prep (fun p => evalB B m p q)) (N+evalN B m) (fun u =>
      Output v ρ (b+(N+evalN B m)) (d+(D+evalD B m)) B m u (ievaluate B m g w)) := by
  rw [← Nat.add_assoc b, ← Nat.add_assoc d]
  refine Spec.seq hp ?_
  intro p hk
  exact eval_spec ht (hk.mono (Nat.le_refl _) (Nat.le_add_left D d))
    (fun i hi => (hq i hi).mono (Nat.le_add_right _ _) (Nat.le_add_right _ _))

theorem binary_spec (ht : Topo m (readLayout m x))
    (hx : Rep v x b d (layoutBits m) desc Words.Expr.var)
    (hq : Mantissa.Codes v ρ b d B m q w) :
    Spec v b (binaryB B m desc q) (binaryN B m) (fun u =>
      Output v ρ (b+binaryN B m) (d+binaryD B m) B m u (ievaluate B m (readLayout m x) w)) := by
  rw [binaryB, binaryN, binaryD, ← Nat.add_assoc b, ← Nat.add_assoc d]
  refine Spec.seq (decode_spec (ρ := ρ) hx) ?_
  exact fun _ hp => eval_spec ht hp
    (fun i hi => (hq i hi).mono (Nat.le_add_right _ _) (Nat.le_add_right _ _))

theorem computes {emit : Mantissa.Engine} (hg : Defect.Ordered G m) (hu : Defect.tau B ≤ 1/32)
    (h : ∀ b, base ≤ b → ∀ d q w, Mantissa.Codes v ρ b d B m q w →
      Spec v b (emit q) N (fun u =>
        Output v ρ (b+N) (d+D) B m u (ievaluate B m (layout G) w))) :
    Mantissa.Computes v ρ base G m B emit N D := by
  by_cases hm : 0 < m
  · exact Mantissa.computes_of_signed hg hu (Mantissa.factor_le_series B hm) h
  · intro b hb d q w hq
    exact (h b hb d q w hq).map fun _ _ i hi => False.elim (by omega)

theorem eval_computes (hg : Defect.Ordered G m) (hu : Defect.tau B ≤ 1/32)
    (hp : Knows v ρ base D m p (layout G)) :
    Mantissa.Computes v ρ base G m B (evalB B m p) (evalN B m) (D+evalD B m) := by
  apply computes hg hu
  intro b hb d q w hq
  rw [← Nat.add_assoc d]
  exact eval_spec (layout_topo hg) (hp.mono hb (Nat.le_add_left D d))
    (fun i hi => (hq i hi).mono (Nat.le_refl _) (Nat.le_add_right _ _))

theorem withLayout_computes {prep : Build Pins} (hg : Defect.Ordered G m)
    (hu : Defect.tau B ≤ 1/32) (hp : ∀ b, base ≤ b →
      Spec v b prep N (fun p => Knows v ρ (b+N) D m p (layout G))) :
    Mantissa.Computes v ρ base G m B (fun q => seqB prep (fun p => evalB B m p q))
      (N+evalN B m) (D+evalD B m) :=
  computes hg hu (fun b hb _ _ _ hq => withLayout_spec (layout_topo hg) (hp b hb) hq)

#print axioms eval_spec
#print axioms binary_spec
#print axioms eval_computes
#print axioms withLayout_computes

end CCV.SeriesDag
