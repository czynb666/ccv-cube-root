import CCV.IndexExpr.Shape

namespace CCV.IndexExpr
open Registers Replay

/-- Use the first expression's inferred result range for the second query.
    The larger word size is used throughout so no repacking is necessary. -/
def routeK (addr : Expr 1) (g : GateExpr 1) (r : Nat) : Nat :=
  max (addr.pin.exponent r) (g.exponent (addr.degree r))

def routeBudget (addr : Expr 1) (g : GateExpr 1) (r n : Nat) :=
  (max addr.pin.regs g.regs * routeK addr g r + 1) * sizeBits n

def Routed (addr : Expr 1) (g : GateExpr 1) (r n i u : Nat) (a : Gate) : Prop :=
  let p := parameter n
  let w := routeK addr g r * sizeBits n
  let B := routeBudget addr g r n
  let f := addr.pin.gen
  i < 2^w ∧ u < 2^w ∧
  Run f.step f.cost B (f.start p none (word w i)) (f.stop .inp (word w u)) ∧
    ∀ q, Run g.gen.step g.gen.cost B (g.gen.start p q (word w u)) (g.gen.stop a.tag (a.out w q))

theorem route (addr : Expr 1) (g : GateExpr 1) (r : Nat) {n i : Nat} (hi : i < (n+2)^r) :
    let u := addr.eval n (arg i)
    Routed addr g r n i u (g.eval n (arg u)) := by
  intro u
  let k := routeK addr g r
  have ha : addr.pin.exponent r ≤ k := Nat.le_max_left ..
  have hg : g.exponent (addr.degree r) ≤ k := Nat.le_max_right ..
  have hp : 0 < k := Nat.le_trans (Nat.le_max_left ..) ha
  have hr : r ≤ k := Nat.le_trans (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)) ha
  have hd : addr.degree r ≤ k := Nat.le_trans (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)) hg
  have hu : u < (n+2)^(addr.degree r) :=
    (addr.small_of_bound r n (arg i) (fun _ => hi) (Nat.le_refl _)).lt
  have fi := Nat.lt_of_lt_of_le hi (Expr.fit_degree n hr)
  have fu := Nat.lt_of_lt_of_le hu (Expr.fit_degree n hd)
  have space {d : Nat} (h : d ≤ max addr.pin.regs g.regs) :
      d * (k * sizeBits n) + 1 ≤ routeBudget addr g r n :=
    Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ h) 1) (log_budget ..)
  exact ⟨fi, fu, (addr.pin.at_id r ha hi).root_run fi (param_fits n hp) (space (Nat.le_max_left ..)),
    fun q => ((g.at_id _ hg hu).answers fu (param_fits n hp) (space (Nat.le_max_right ..)) q).compile⟩

/-- Starting with the logical port, return its absolute address and then
    answer both predecessor queries and the tag at that very word. -/
theorem Shape.route_value (S : Shape) {z p : Nat} (hp : p < 2 * Shape.dim S.n z)
    (rest : GateExpr 1) :
    Routed S.port (S.program rest) S.degree z p (S.value z p) ((S.family z).gate (S.value z p)) := by
  have hg := S.program_eq rest (S.value_lt hp) (fun h => False.elim (h (Mux.known_value ..)))
  have h := route S.port (S.program rest) S.degree (S.port_id hp)
  dsimp only at h
  rwa [S.eval_port, hg] at h

#print axioms route
#print axioms Shape.route_value

end CCV.IndexExpr
