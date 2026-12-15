import CCV.SeriesDag.Matrix
import CCV.SeriesDag.Alu
import CCV.SeriesDag.Trees
import CCV.Mantissa.Widths

namespace CCV.SeriesDag
open Sharing Series

variable {B m d : Nat} {p : Pins} {q : Mantissa.Lines} {g : Nat → Row} {w : IVec}

/-- A repeated parent receives the full scale for every assignment of the weight bits. -/
theorem imat_repeated_check {v : Trace} {ρ : Env} {b i j : Nat}
    (hp : Knows v ρ b d m p g) (hq : Mantissa.Codes v ρ b d B m q w)
    (hi : i < m) (hj : j < m) (he : g i = .avg j j) :
    let W := width B m
    Spec v b (imatB B m p q) (imatN W m)
      (fun U => Z v ρ (b+imatN W m) (d+imatD W) W (U.1 i j) (radix B)) := by
  apply (imat_spec alu hp hq).map
  intro U hU
  have h := hU.1 i hi j hj
  have e : imat B g w i j = radix B := by simp [imat, mark, he] <;> omega
  rwa [e] at h

/-- Read the signed output of the actual extended DAG, with no arithmetic hypotheses. -/
theorem compile_geom {D : Replay.Dag} {xs : List Bool} (ht : Topo m g)
    (hp : Knows (dagTrace D xs) (D.eval xs) D.size d m p g)
    (hq : ∀ i, i < m → Mantissa.CodeAt D xs d B (q i) (w i)) :
    let F := geomB B m p q
    let C := compile D F
    Mantissa.Built D F (geomN B m) ∧ ∀ i, i < m → ∀ j, j < m →
      let a := (F D.size).out i j
      DivBus C (width B m) (d+geomD B m) a ∧
      signedAt C xs (width B m) a = igeom B m g w i j := by
  intro F C
  let a := F D.size
  have hp' : Knows (dagTrace C xs) (D.eval xs) D.size d m p g :=
    ⟨fun i hi => (hp.plus i hi).extend a, fun i hi => (hp.minus i hi).extend a,
     fun i hi j hj => (hp.inv i hi j hj).extend a, fun i hi j hj => (hp.lhs i hi j hj).extend a,
     fun i hi j hj => (hp.rhs i hi j hj).extend a⟩
  have hq' : Mantissa.Codes (dagTrace C xs) (D.eval xs) D.size d B m q w :=
    fun i hi => (hq i hi).extend a
  have ho := (verified_codes ht (hq'.valid g)).bounded
  obtain ⟨hn,hs,hg,hr⟩ := compile_spec (d := D) (x := xs) (p := F) (geom_spec alu trees ho hp' hq')
  refine ⟨⟨hn,hs,hg⟩, ?_⟩
  intro i hi j hj
  obtain ⟨_,hx,he⟩ := hr i hi j hj
  exact ⟨fun k hk => ⟨Nat.lt_of_lt_of_le (hx k hk).lt (Nat.le_of_eq hn.symm), (hx k hk).depth⟩,
    hx.signedAt_eq.trans he⟩

#print axioms imat_repeated_check
#print axioms compile_geom

end CCV.SeriesDag
