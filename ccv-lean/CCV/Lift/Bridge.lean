import CCV.Lift.Wiring

namespace CCV.Lift

open CCV.Model

variable {l : Lang} {γ α V L : Type} {K : Kernel γ α} {emit : γ → Block l}
  {gs hs : List γ} {s : Store α} {A : Alg l V} {P : α → V → L → Prop}
  {T : γ → List L → List L → Prop} {d : Store L}

structure Template (K : Kernel γ α) (emit : γ → Block l) : Prop where
  scope : Scoped K emit
  shape : Matches K emit
  alloc : Allocates K emit

theorem Template.realize (h : Template K emit) (A : Alg l V) (tr : K.Trace gs s) :
    Compiled K emit A gs s := compile_correct A tr h.scope h.shape

theorem Template.wiring (h : Template K emit) (tr : K.Trace gs s) :
    Topo (compile K.refs emit gs).rows ∧ Owners (compile K.refs emit gs).ports ∧
    (compile K.refs emit gs).ports.Valid ∧ (compile K.refs emit gs).ports.used = s.used := by
  let U : Alg l Unit := ⟨fun _ => (), fun _ _ => (), fun _ _ _ => ()⟩
  have hc := h.realize U tr
  exact ⟨hc.topo, compile_owners U tr h.scope h.shape h.alloc, hc.addresses⟩

/-- A single choice of payloads for the *whole* arithmetic DAG. No record
index appears in the assertion that the final archive is certified. -/
structure Certified (K : Kernel γ α) (emit : γ → Block l) (A : Alg l V)
    (P : α → V → L → Prop) (T : γ → List L → List L → Prop)
    (gs : List γ) (s : Store α) (d : Store L) : Prop where
  template : Template K emit
  compiled : Compiled K emit A gs s
  history : History K.refs T gs d
  link : ∀ p, Linked P (s.out p) ((compile K.refs emit gs).sample A p) (d.out p)

theorem certify (tr : K.Trace gs s) (ok : Template K emit) (rule : Local K emit A P T) :
    ∃ d, Certified K emit A P T gs s d := by
  obtain ⟨d, hist, link⟩ := lift_history tr rule
  have hc := ok.realize A tr
  refine ⟨d, ok, hc, hist, fun p => ?_⟩
  rw [hc.sample]
  exact link p

namespace Certified

theorem all_ports (h : Certified K emit A P T gs s d) (p : Nat) (a : α)
    (hp : s.out p = some a) :
    ∃ i b c, (compile K.refs emit gs).ports.out p = some i ∧
      i < (compile K.refs emit gs).rows.length ∧
      read A (compile K.refs emit gs).rows i = some b ∧ d.out p = some c ∧
      c ∈ History.saved d ∧ P a b c := by
  obtain ⟨i, hi, hb, _⟩ := (h.compiled.port p).address hp
  obtain ⟨b, c, hv, hd, pr⟩ := (h.link p).witness hp
  exact ⟨i, b, c, hi, hb, by simpa [Net.sample, hi] using hv,
    hd, (h.history.mem_saved c).mpr ⟨p, hd⟩, pr⟩

theorem vacant (h : Certified K emit A P T gs s d) {p : Nat} (hp : s.out p = none) :
    (compile K.refs emit gs).ports.out p = none ∧
    (compile K.refs emit gs).sample A p = none ∧ d.out p = none := by
  have hl := h.link p
  have sh := (h.compiled.port p).shape
  rw [hp] at hl sh
  have empty {u v} (e : Linked P none u v) : u = none ∧ v = none := by
    cases e; exact ⟨rfl, rfl⟩
  refine ⟨?_, empty hl⟩
  cases he : (compile K.refs emit gs).ports.out p <;> simp [he] at sh ⊢

/-- A prefix reuses the same witnesses even for nondeterministic local rules. -/
theorem initial (h : Certified K emit A P T (gs ++ hs) s d) :
    ∃ u c, Certified K emit A P T gs u c ∧ ∀ p < 2 * gs.length,
      s.out p = u.out p ∧ d.out p = c.out p ∧
      (compile K.refs emit (gs ++ hs)).sample A p = (compile K.refs emit gs).sample A p := by
  obtain ⟨u, tr, hu⟩ := h.compiled.trace.initial
  obtain ⟨c, hist, hc⟩ := h.history.initial
  have pre := h.template.realize A tr
  rw [tr.time] at hu
  refine ⟨u, c, ⟨h.template, pre, hist, ?_⟩,
    fun p hp => ⟨hu p hp, hc p hp, pre.prefix_sample hs hp⟩⟩
  intro p
  by_cases hp : p < 2 * gs.length
  · rw [← hu p hp, ← hc p hp, ← pre.prefix_sample hs hp]
    exact h.link p
  · have outside {X : Type} (w : Store X) (valid : w.Valid) (t : w.time = gs.length) :
        w.out p = none := by
      cases e : w.out p with
      | none => rfl
      | some b => exact False.elim (hp (t ▸ valid.bound p b e))
    have ht := (compile_time K.refs emit gs)
    rw [outside u tr.valid tr.time, outside c hist.valid hist.time,
      Net.sample, outside _ pre.addresses.1 ht]
    exact .absent

/-- Any pointwise readout theorem for one certified, bounded wire transfers
to arbitrary row approximations. `obs` need not even be defined off the DAG. -/
theorem readout {W : Type} (h : Certified K emit A P T gs s d)
    (obs : Nat → Option W) (near : V → W → Prop) (good : L → Prop) (decode : W → α)
    (accurate : ∀ i b, read A (compile K.refs emit gs).rows i = some b →
      ∃ w, obs i = some w ∧ near b w)
    (bounded : ∀ c ∈ History.saved d, good c)
    (correct : ∀ a b c w, P a b c → good c → near b w → decode w = a) (p : Nat) :
    (((compile K.refs emit gs).ports.out p).bind obs).map decode = s.out p := by
  cases hp : s.out p with
  | none => rw [(h.vacant hp).1]; rfl
  | some a =>
    obtain ⟨i, b, c, hi, _, hv, _, hc, pr⟩ := h.all_ports p a hp
    obtain ⟨w, hw, close⟩ := accurate i b hv
    simp [hi, hw, correct a b c w pr (bounded c hc) close]

end Certified

#print axioms Template.wiring
#print axioms certify
#print axioms Certified.all_ports
#print axioms Certified.initial
#print axioms Certified.readout

end CCV.Lift
