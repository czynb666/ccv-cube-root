import CCV.Encoding.Accept

namespace CCV.Encoding

open Model Words

/-- Occurrence `u` in row `i` selects slot `p`. Unused occurrences select nothing. -/
def predMask (w n m i u p : Nat) : Expr :=
  atRow w n m i fun g => .lit (decide (g.refs[u]? = some p))

def route (w n m i u : Nat) (data : Nat → Expr) : Expr :=
  anyTree (2*n) fun p => .and (predMask w n m i u p) (data p)

def loadBit (w n m i : Nat) : Expr :=
  anyTree m fun a => .and (isRow w i (.input a)) (.var (n * stride w + a))

variable {w n m i u p : Nat} {ρ x : Nat → Bool} {gs : List BGate} {g : BGate}

theorem Parsed.eval_predMask (a : Parsed w n m ρ gs) (e : gs[i]? = some g) (u p : Nat) :
    (predMask w n m i u p).eval ρ = true ↔ g.refs[u]? = some p := by
  rw [predMask, a.eval_atRow e, Expr.eval, decide_eq_true_eq]

theorem Parsed.eval_route_iff (a : Parsed w n m ρ gs) (e : gs[i]? = some g) (u : Nat)
    (data : Nat → Expr) :
    (route w n m i u data).eval ρ = true ↔ ∃ p, g.refs[u]? = some p ∧ (data p).eval ρ = true := by
  simp only [route, eval_anyTree, Expr.eval, Bool.and_eq_true, a.eval_predMask e]
  exact ⟨fun ⟨p, _, h⟩ => ⟨p, h⟩, fun ⟨p, he, h⟩ =>
    ⟨p, (a.bounded i g e).2 p (List.mem_iff_getElem?.mpr ⟨u, he⟩), he, h⟩⟩

theorem Parsed.eval_route (a : Parsed w n m ρ gs) (e : gs[i]? = some g)
    (hu : g.refs[u]? = some p) (data : Nat → Expr) :
    (route w n m i u data).eval ρ = (data p).eval ρ := by
  apply Bool.eq_iff_iff.mpr
  rw [a.eval_route_iff e]
  simp [hu]

theorem Parsed.eval_loadBit (a : Parsed w n m ρ gs) {k : Nat} (e : gs[i]? = some (.input k)) :
    (loadBit w n m i).eval ρ = ρ (n * stride w + k) := by
  have hr := ((decodeNet_iff.mp a.decoded).2 i (row_lt a.decoded e)).trans e
  apply Bool.eq_iff_iff.mpr
  simp [loadBit, eval_anyTree, Expr.eval, eval_isRow, hr]
  constructor
  · rintro ⟨_, _, rfl, h⟩
    exact h
  · exact fun h => ⟨k, a.inputs i k e, rfl, h⟩

/-- A valid selected occurrence has a unique source, represented in the final archive.
`data` is an arbitrary previous-stage array; its contents need not be gate values. -/
theorem routed_occurrence {s : Nat} (h : (accept w n m s).eval ρ = true) (x : Nat → Bool)
    (data : Nat → Expr) :
    ∃ gs t, decodeNet w n ρ = some gs ∧ bRun x gs = some t ∧
      ∀ (i : Nat) (g : BGate), gs[i]? = some g → ∀ (u p : Nat), g.refs[u]? = some p →
        p < 2*i ∧ (∃ b, t.out p = some b) ∧
        (∀ q, (predMask w n m i u q).eval ρ = true ↔ q = p) ∧
        (route w n m i u data).eval ρ = (data p).eval ρ := by
  obtain ⟨gs, hd, hi, _, t, run⟩ := (eval_accept _ _ _ _ ρ x).mp h
  have l := (bRun_iff_legal x gs).mp ⟨t, run⟩
  have a := parsed_of_legal hd hi l
  refine ⟨gs, t, hd, run, ?_⟩
  intro i g e u p hu
  have hp := List.mem_iff_getElem?.mpr ⟨u, hu⟩
  obtain ⟨j, f, ej, _, hprod⟩ := (l.1 i g e).2 p hp
  refine ⟨l.ref_lt e hp, ((bRun_shape run).2.2.2 p).mpr ⟨j, f, ej, hprod⟩, ?_,
    a.eval_route e hu data⟩
  intro q
  rw [a.eval_predMask e, hu, Option.some.injEq, eq_comm]

#print axioms Parsed.eval_route_iff
#print axioms Parsed.eval_loadBit
#print axioms routed_occurrence

end CCV.Encoding
