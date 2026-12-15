import CCV.Pressure.Finite
import CCV.Model.Equations

namespace CCV.Pressure

open Model

variable {A B G : Type}

/-- An interpretation of loads and comparisons on the same slots. -/
structure Realizes (g : Ops A) (r : A) (L : Kernel G B) (f : BGate → G) (e : A → B) : Prop where
  refs : ∀ b, L.refs (f b) = b.refs
  load : ∀ i v, L.eval (f (.input i)) v = some (some (e r), none)
  cmp : ∀ a b (v : Nat → Option B) (x y : A), v a = some (e x) → v b = some (e y) →
    L.eval (f (.cmp a b)) v = some (some (e (g.meet x y)), some (e (g.join x y)))

namespace Realizes

variable {g : Ops A} {r : A} {L : Kernel G B} {f : BGate → G} {e : A → B}
  (h : Realizes g r L f e)

include h

private theorem loads (ns : List Nat) :
    ∃ t, L.Trace ((ns.map BGate.input).map f) t ∧
      ∀ i < ns.length, t.out (2*i) = some (e r) := by
  induction ns using Named.snocInduction with
  | nil => exact ⟨Store.empty, .empty, by simp⟩
  | snoc ns j ih =>
    obtain ⟨t,ht,ho⟩ := ih
    have ht' : t.time = ns.length := by simp [ht.time]
    let z := (some (e r), (none : Option B))
    have event : L.Event t (f (.input j)) z :=
      ⟨ht.valid, by simp [h.refs, BGate.refs], by simp [h.refs, BGate.refs], h.load _ _⟩
    rw [List.map_append, List.map_append, List.map_singleton, List.map_singleton]
    refine ⟨_,.snoc ht event,?_⟩
    intro i hi
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hu : i < ns.length
    · rw [Store.push_old _ _ _ (by omega), ho i hu]
    · rw [show i = t.time by omega, Store.push_left]

private theorem used (gs : List BGate) :
    (gs.map f).flatMap L.refs = gs.flatMap BGate.refs := by
  induction gs with
  | nil => rfl
  | cons p ps ih => simp only [List.map_cons, List.flatMap_cons, ih, h.refs]

/-- The public compiler's live-port invariant gives freshness also for the
second execution; the input symbols and comparison values may be different. -/
theorem simulate {w : Nat} (ps : List (Fin w × Fin w)) (hne : ∀ p ∈ ps, p.1 ≠ p.2) :
    ∃ t, L.Trace ((Named.compile Fin.val ps).map f) t ∧
      ∀ i, t.out (Named.port ps i) = some (e (Pressure.run g (fun _ => r) ps i)) := by
  induction ps using Named.snocInduction with
  | nil =>
    obtain ⟨t,ht,ho⟩ := h.loads (List.ofFn (fun i : Fin w => i.val))
    refine ⟨t,?_,fun i => ho i.val (by simp)⟩
    change L.Trace (((List.ofFn (fun i : Fin w => i.val)).map BGate.input ++ []).map f) t
    simpa using ht
  | snoc ps p ih =>
    obtain ⟨a,b⟩ := p
    have ab : a ≠ b := hne _ (by simp : (a,b) ∈ ps ++ [(a,b)])
    obtain ⟨t,ht,ho⟩ := ih (fun q hq => hne q (by simp [hq]))
    obtain ⟨s,hs,hm⟩ := Named.simulate (fun _ => true) Fin.val ps
    have usedEq : t.used = s.used := by rw [ht.used, h.used, (bRun_linear hs).2.1]
    have fresh (i : Fin w) : t.Live (Named.port ps i) :=
      ⟨⟨_,ho i⟩, by rw [usedEq]; exact hm.live _⟩
    have ht' : t.time = w + Named.count ps := by rw [ht.time, List.length_map, Named.compile_length]
    have diff : Named.port ps a ≠ Named.port ps b := fun eq => ab (Named.port_injective ps eq)
    let v := Pressure.run g (fun _ => r) ps
    let z := (some (e (g.meet (v a) (v b))), some (e (g.join (v a) (v b))))
    let cmp := f (.cmp (Named.port ps a) (Named.port ps b))
    have event : L.Event t cmp z := by
      refine ⟨ht.valid, by simp [cmp, h.refs, BGate.refs, diff], ?_,
        h.cmp _ _ _ _ _ (ho a) (ho b)⟩
      intro p hp
      simp only [cmp, h.refs, BGate.refs, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> exact fresh _
    rw [Named.compile_snoc, List.map_append]
    simp only [Named.emit, ite_eq_right ab, List.map_singleton]
    refine ⟨_, .snoc ht event, ?_⟩
    intro i
    rw [Named.port_snoc, ite_eq_right ab, ← ht', Pressure.run_snoc]
    by_cases ia : i = a
    · subst i; simp [Pressure.step, z, v]
    by_cases ib : i = b
    · subst i; simp [Pressure.step, z, v, ia]
    have bound := Named.port_lt ps i
    rw [ite_eq_right ia, ite_eq_right ib, Store.push_old _ _ _ (by omega), ho]
    simp [Pressure.step, ia, ib]

end Realizes

def evalGate (g : Ops A) (r : A) : BGate → (Nat → Option A) → Option (Option A × Option A)
  | .input _, _ => some (some r, none)
  | .cmp a b, v => do
    let x ← v a
    let y ← v b
    pure (some (g.meet x y), some (g.join x y))
  | _, _ => none

/-- Arithmetic semantics at the actual `BGate` addresses. Other opcodes are rejected. -/
def arithmetic (g : Ops A) (r : A) : Kernel BGate A where
  refs := BGate.refs
  eval := evalGate g r
  locality := by
    intro b v w h
    cases b <;> simp [BGate.refs] at h <;> simp [evalGate, h]
  reads := by
    intro b v z h p hp
    cases b with
    | cmp a b =>
      cases hx : v a <;> cases hy : v b <;> simp [evalGate, hx, hy] at h
      simp only [BGate.refs, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact ⟨_,hx⟩
      · exact ⟨_,hy⟩
    | _ => simp [evalGate] at h <;> simp [BGate.refs] at hp

theorem recorded_value (d : Nat) (g : Ops A) (r : A) :
    ∃ t, (arithmetic g r).exec (gates d) = some t ∧
      (arithmetic g r).Equations (gates d) t.out ∧ t.out (port d) = some (exactValue d g r) := by
  have h : Realizes g r (arithmetic g r) id id := by
    refine ⟨fun _ => rfl, fun _ _ => rfl, ?_⟩
    intro a b v x y hx hy
    simp [arithmetic, evalGate, hx, hy]
  obtain ⟨t,ht,ho⟩ := h.simulate _ (distinct d)
  rw [List.map_id] at ht
  exact ⟨t,ht.exec,ht.equations,ho _⟩

#print axioms Realizes.simulate
#print axioms recorded_value

end CCV.Pressure
