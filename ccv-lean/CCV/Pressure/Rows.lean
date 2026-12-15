import CCV.Pressure.Statement
import CCV.Lift.BooleanNet
import CCV.Lift.PlaneNet

namespace CCV.Pressure

open Model Lift

variable {A V G B : Type} {l : Lang} {g : Ops A} {r : A} {P : A → Prop}
  {m : BGate → G} {emit : G → Block l} {alg : Alg l V} {e : A → V}

/-- The local row calculation on the reachable part of the alphabet. -/
structure Interprets (g : Ops A) (r : A) (P : A → Prop) (m : BGate → G)
    (emit : G → Block l) (alg : Alg l V) (e : A → V) : Prop where
  init : P r
  load : ∀ i v, Block.eval (emit (m (.input i))) alg v = (some (e r), none)
  cmp : ∀ i j (v : Nat → Option V) x y, P x → P y → v i = some (e x) → v j = some (e y) →
    P (g.meet x y) ∧ P (g.join x y) ∧ Block.eval (emit (m (.cmp i j))) alg v =
      (some (e (g.meet x y)), some (e (g.join x y)))

namespace Interprets

variable (law : Interprets g r P m emit alg e)
include law

private theorem event {s : Store A} {b : BGate} {z : Pair A}
    (ev : (arithmetic g r).Event s b z) (v : Nat → Option V)
    (hp : ∀ i x, s.out i = some x → P x) (hv : ∀ i, v i = (s.out i).map e) :
    (∀ x, z.1 = some x → P x) ∧ (∀ y, z.2 = some y → P y) ∧
    Block.eval (emit (m b)) alg v = (z.1.map e, z.2.map e) := by
  have eq : evalGate g r b s.out = some z := ev.result
  cases b with
  | input i =>
    simp [evalGate] at eq
    subst z
    exact ⟨by simpa using law.init, by simp, law.load i v⟩
  | cmp i j =>
    obtain ⟨x,hx⟩ := (ev.live i (by simp [arithmetic, BGate.refs])).1
    obtain ⟨y,hy⟩ := (ev.live j (by simp [arithmetic, BGate.refs])).1
    obtain ⟨h1,h2,h3⟩ := law.cmp i j v x y (hp _ _ hx) (hp _ _ hy)
      (by rw [hv,hx]; rfl) (by rw [hv,hy]; rfl)
    simp [evalGate, hx, hy] at eq
    subst z
    exact ⟨by simpa using h1, by simpa using h2, h3⟩
  | _ => cases eq

private theorem replay (L : Kernel G B) {gs : List BGate} {s : Store A}
    (tr : (arithmetic g r).Trace gs s) :
    let t := numeric L emit alg (gs.map m)
    t.time = s.time ∧ (∀ p x, s.out p = some x → P x) ∧
      ∀ p, t.out p = (s.out p).map e := by
  induction tr with
  | empty => exact ⟨rfl, by simp [Store.empty], fun _ => rfl⟩
  | @snoc gs s b z tr ev ih =>
    obtain ⟨time,hp,hv⟩ := ih
    obtain ⟨h1,h2,h3⟩ := law.event ev _ hp hv
    simp only [List.map_append, List.map_singleton, History.numeric_snoc, Store.push_time, time]
    refine ⟨trivial,?_,?_⟩
    · intro p x hx
      simp only [Store.push] at hx
      split at hx
      · exact h1 _ hx
      · split at hx
        · exact h2 _ hx
        · exact hp _ _ hx
    · intro p
      simp only [Store.push, time, h3]
      split
      · rfl
      · split
        · rfl
        · exact hv _

theorem sample (d : Nat) {L : Kernel G B} {s : Store B} (ok : Template L emit)
    (tr : L.Trace ((gates d).map m) s) :
    (Lift.compile L.refs emit ((gates d).map m)).sample alg (port d) =
      some (e (exactValue d g r)) := by
  obtain ⟨u,hu,_,out⟩ := recorded_value d g r
  rw [(ok.realize alg tr).sample, (law.replay L (Kernel.trace_of_exec hu)).2.2, out]
  rfl

end Interprets

open Lean.Grind

variable {K : Type} [Field K]

def scalarAlg (R : K) : Alg Scalar.lang K where
  src
    | true => R
    | false => R⁻¹
  un _ x := x⁻¹
  bin _ x y := (x+y)/2

variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
  {R : K}

private theorem mean_bump {x : K} (hr : 1 < R) (hx : 0 < x) :
    ((x/2)⁻¹ + R⁻¹)/2 = 1/x + 1/(2*R) := by
  have := pos_div hx (show (0 : K) < 2 by grind)
  grind

private theorem parallel_mean {x y : K} (hx : 0 < x) (hy : 0 < y) :
    1/(x⁻¹ + y⁻¹) = x*y/(x+y) := by
  have := pos_inv hx
  have := pos_inv hy
  grind

private theorem scalar_interpret (hr : 1 < R) :
    Interprets (scalar R) R (Valid R) id (Scalar.emit (fun _ => true)) (scalarAlg R) id := by
  have tr := scalar_transport hr
  refine ⟨⟨by grind,by grind⟩,fun _ _ => rfl,?_⟩
  intro i j v x y hx hy hxi hyj
  refine ⟨tr.meet hx hy,tr.join hx hy,?_⟩
  have xp := hx.1
  have yp := hy.1
  have xi := pos_inv xp
  have yi := pos_inv yp
  simp only [id] at hxi hyj
  simp only [id, Scalar.emit, Scalar.meetExpr, Scalar.joinExpr, Block.eval, Expr.eval,
    Option.bind_some, Option.map_some, scalarAlg, hxi, hyj, scalar]
  rw [mean_bump hr (show 0 < x⁻¹ + y⁻¹ by grind), parallel_mean xp yp,
    mean_bump hr (show 0 < x + y by grind)]

theorem scalar_rows (d : Nat) (hr : 1 < R) :
    (Scalar.net (fun _ => true) (gates d)).sample (scalarAlg R) (port d) =
      some (exactValue d (scalar R) R) := by
  obtain ⟨s,hs,_⟩ := boolean_execution d
  have tr := bRun_iff_trace.mp hs
  have ht := (scalar_interpret hr).sample d (s := s) (Scalar.template (fun _ => true))
    (by rw [List.map_id]; exact tr)
  rw [List.map_id] at ht
  exact ht

#print axioms Interprets.sample
#print axioms scalar_rows

end CCV.Pressure
