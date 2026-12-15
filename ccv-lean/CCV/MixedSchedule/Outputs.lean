import CCV.MixedSchedule.Route
import CCV.MixedSchedule.ReadoutPriority

namespace CCV.MixedSchedule.Route

open Words Sharing
open Encoding.Extra.Mixed (Data)

abbrev Outlets := Nat → Nat → Bus

def allB (P N : Nat) (panel : RowLayout.Grid) (src : Bus) : Build Outlets :=
  parB (2*P) (N * cost P N) fun p => parB N (cost P N) (muxB P N panel src p)

def total (P N : Nat) := 2*P * (N * cost P N)

variable {P N a m p z d : Nat} {v : Trace} {ρ : Env} {b : Data m P N}
    {f : Tape P N} {src : Bus} {panel : RowLayout.Grid} {out : Outlets}

def Routed (v : Trace) (ρ : Env) (z d : Nat) (b : Data m P N) (f : Tape P N) (out : Outlets) :=
  ∀ p, p < 2*P → ∀ c : Fin N, Rep v ρ z d (width P N) (out p c)
    (fun k => .lit ((cell b f p c).getLsbD k))

theorem PanelWires.mono {z' d' : Nat} (h : PanelWires v ρ z d b panel) (hz : z ≤ z') (hd : d ≤ d') :
    PanelWires v ρ z' d' b panel := fun i hi j hj => (h i hi j hj).mono hz hd

theorem TapeWires.mono {z' d' : Nat} (h : TapeWires v ρ z d f src) (hz : z ≤ z') (hd : d ≤ d') :
    TapeWires v ρ z' d' f src := fun k => (h k).mono hz hd

theorem all_spec (hy : PanelWires v ρ z d b panel) (hf : TapeWires v ρ z d f src) :
    Spec v z (allB P N panel src) (total P N)
      (Routed v ρ (z+total P N) (d+height P+1) b f) := by
  let R (p c : Nat) (a : Bus) := ∀ hc : c < N,
    Rep v ρ (z+total P N) (d+height P+1) (width P N) a
      (fun k => .lit ((cell b f p ⟨c,hc⟩).getLsbD k))
  refine (Spec.par (p := fun p => parB N (cost P N) (muxB P N panel src p))
    (fun p r => ∀ c, c < N → R p c (r c)) ?_).map ?_
  · intro p hp
    apply Spec.par (R p)
    intro c hc
    have hb : z ≤ z+p*(N*cost P N)+c*cost P N := by omega
    refine (mux_spec (hy.mono hb (Nat.le_refl d)) (hf.mono hb (Nat.le_refl d)) hp ⟨c,hc⟩).map ?_
    intro a ha _
    have hp' := Nat.mul_le_mul_right (N*cost P N) hp
    have hc' := Nat.mul_le_mul_right (cost P N) hc
    rw [Nat.succ_mul] at hp' hc'
    exact ha.mono (by unfold total; omega) (Nat.le_refl _)
  · exact fun _ h p hp c => h p hp c.val c.isLt c.isLt

def addr (out : Outlets) (p : Nat) : Readout.Address N := fun c => out p c.val

theorem Routed.inputs (hr : Routed v ρ z d b f out) (hp : p < 2*P) :
    Readout.Inputs (addr out p) v.val (cell b f p) := by
  intro i
  apply word_sval
  intro j hj
  exact (hr p hp i j hj).eval

/-- The expression reads the same acceptance and kind pins even on invalid
    records. The first kind has priority, as in `MixedInput.readKind`. -/
def line (P : Nat) (panel : RowLayout.Grid) (out : Outlets) (p : Nat)
    (u : Model.Val (a+1)) : Expr :=
  let bit := Expr.var (panel p 0)
  let plane := Expr.var (panel p 1)
  let test := fun k => Readout.output P (addr out p) k u
  .and (.var (panel (4*P+2) 0))
    (.or (.and bit (test .bit)) (.and (.and (.not bit) plane) (test .plane)))

theorem line_depth (P : Nat) (panel : RowLayout.Grid) (out : Outlets) (p : Nat)
    (u : Model.Val (a+1)) : (line P panel out p u).depth ≤
      Readout.latency P (a+1) 8 + 2*Series.rounds (a+1) + 7 := by
  have := Readout.output_depth P (addr out p) .bit u
  have := Readout.output_depth P (addr out p) .plane u
  simp only [line, Expr.depth]
  omega

theorem line_eval {b : Data m P (a+1)} {f : Tape P (a+1)} (hy : PanelWires v ρ z d b panel)
    (hr : Routed v ρ z d b f out) (hp : p < 2*P) (u : Model.Val (a+1)) :
    (line P panel out p u).eval v.val = true ↔ MixedInput.ok b = true ∧
      (MixedInput.readKind P (MixedInput.output b) p).map (fun k => readout k (cell b f p)) = some u := by
  have flag : v.val (panel (4*P+2) 0) = MixedInput.ok b :=
    (hy (4*P+2) (by unfold MixedInput.bands; omega) 0 (by unfold MixedInput.pitch; omega)).eval
  have kind (j : Nat) (hj : j ≤ 1) : v.val (panel p j) = MixedInput.output b p j :=
    (hy p (by unfold MixedInput.bands; omega) j (by unfold MixedInput.pitch; omega)).eval
  simp only [line, Expr.eval, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Readout.output_eval (hr.inputs hp), flag, kind 0 (by decide), kind 1 (by decide),
    MixedInput.readKind, ite_eq_left hp]
  cases MixedInput.output b p 0 <;> cases MixedInput.output b p 1 <;> simp

theorem cost_bound (P N : Nat) : total P N ≤ 2*P * (N * (width P N * (8*(17*P+1)))) := by
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_left
  rw [slots, height, Nat.add_comm 1, Nat.pow_succ, Nat.pow_succ]
  by_cases h : 0 < 17*P
  · have := Series.rounds_upper h; omega
  · rw [show 17*P = 0 by omega]; decide

#print axioms all_spec
#print axioms Routed.inputs
#print axioms line_depth
#print axioms line_eval
#print axioms cost_bound

end CCV.MixedSchedule.Route
