import CCV.MixedSchedule.Serial

namespace CCV.MixedSchedule.Route

open Encoding.Extra.Mixed
open MixedInput (output)
open Words Sharing

variable {P m N p i : Nat} {b : Data m P N}

/-- The first half contains the address one-hot bits. The second half
    contains the same coordinate bit at each candidate row. -/
def selector (P : Nat) : Expr := Encoding.Circuit.clip (17*P + 17*P)
  (Encoding.anyTree (17*P) fun r => .and (.var r) (.var (17*P+r)))

def height (P : Nat) := 1 + Series.rounds (17*P)

theorem selector_height (P : Nat) : (selector P).depth ≤ height P := by
  rw [selector, Encoding.Circuit.clip_depth]
  exact Encoding.depth_anyTree_of_le (Series.rounds_cover _) (fun _ _ => Nat.le_refl _)

theorem selector_eval (P : Nat) (ρ : Env) :
    (selector P).eval ρ = true ↔ ∃ r, r < 17*P ∧ ρ r = true ∧ ρ (17*P+r) = true := by
  rw [selector, RowLayout.clip_val, Encoding.eval_anyTree]
  apply exists_congr
  intro r
  apply and_congr_right
  intro hr
  simp only [Expr.eval, Bool.and_eq_true, RowLayout.truncate,
    ite_eq_left (by omega : r < 17*P + 17*P), ite_eq_left (by omega : 17*P+r < 17*P+17*P)]

def wire (N P r c d : Nat) := (r*N+c)*width P N + d

def sources (b : Data m P N) (f : Tape P N) (p c d : Nat) : Env := fun z =>
  if z < 17*P then output b p (z+3) else Encoding.Extra.extend f (wire N P (z-17*P) c d)

def cell (b : Data m P N) (f : Tape P N) (p : Nat) : Cell P N := fun c =>
  wordLE fun d => (selector P).eval (sources b f p c d)

theorem cell_at (b : Data m P N) (f : Tape P N) (p : Nat) (c : Fin N) (d : Fin (width P N)) :
    (cell b f p c).getLsbD d.val = true ↔
      ∃ r, r < 17*P ∧ output b p (r+3) = true ∧
        Encoding.Extra.extend f (wire N P r c d) = true := by
  rw [cell, wordLE_at, selector_eval]
  apply exists_congr
  intro r
  apply and_congr_right
  intro hr
  simp only [sources, ite_eq_left hr, ite_eq_right (by omega : ¬ 17*P+r < 17*P),
    Nat.add_sub_cancel_left]

theorem cell_eq (ha : MixedInput.ok b = true) (hp : p < 2*P) (hi : i < 17*P)
    (he : (Lift.Mixed.net b.input (List.ofFn (MixedInput.records b))).ports.out p = some i)
    (f : Tape P N) :
    cell b f p = takeBank f ⟨i,Nat.lt_of_lt_of_le hi (Nat.le_max_right _ _)⟩ := by
  obtain ⟨h,_,hw⟩ := MixedInput.accepted ha
  let row : Fin (pad P) := ⟨i,Nat.lt_of_lt_of_le hi (Nat.le_max_right _ _)⟩
  funext c
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  let d : Fin (width P N) := ⟨k,hk⟩
  change (cell b f p c).getLsbD d.val = (takeBank f row c).getLsbD d.val
  apply Bool.eq_iff_iff.mpr
  rw [cell_at, takeBank, wordLE_at]
  have e : Encoding.Extra.extend f (wire N P i c d) = f (pin row c d) := by
    change Encoding.Extra.extend f (pin row c d).val = _
    rw [Encoding.Extra.extend, dite_eq_left (pin row c d).isLt]
  constructor
  · rintro ⟨r,hr,hz,hy⟩
    obtain rfl := Option.some.inj (he.symm.trans ((MixedInput.address_iff h hw hp hr).mp hz))
    exact e.symm.trans hy
  · exact fun hy => ⟨i,hi,(MixedInput.address_iff h hw hp hi).mpr he,e.trans hy⟩

/-- A relocatable selector from actual panel and tape addresses. -/
def cables (P N : Nat) (panel : RowLayout.Grid) (f : Bus) (p c d : Nat) : Bus := fun z =>
  if z < 17*P then panel p (z+3) else f (wire N P (z-17*P) c d)

def muxB (P N : Nat) (panel : RowLayout.Grid) (f : Bus) (p c : Nat) : Build Bus :=
  parB (width P N) (slots (height P)) fun d => patch (height P) (selector P) (cables P N panel f p c d)

def cost (P N : Nat) := width P N * slots (height P)

variable {v : Trace} {ρ : Env} {z dep : Nat} {panel : RowLayout.Grid} {src : Bus} {f : Tape P N}

def PanelWires (v : Trace) (ρ : Env) (z dep : Nat) (b : Data m P N) (panel : RowLayout.Grid) :=
  ∀ i, i < MixedInput.bands P → ∀ j, j < MixedInput.pitch P →
    Bit v ρ z dep (panel i j) (.lit (output b i j))

def TapeWires (v : Trace) (ρ : Env) (z dep : Nat) (f : Tape P N) (src : Bus) :=
  ∀ k : Fin (coords P N * width P N), Bit v ρ z dep (src k) (.lit (f k))

theorem sources_rep (hy : PanelWires v ρ z dep b panel) (hf : TapeWires v ρ z dep f src)
    (hp : p < 2*P) (c : Fin N) (d : Fin (width P N)) :
    Rep v (sources b f p c d) z dep (17*P+17*P) (cables P N panel src p c d) Expr.var := by
  intro k hk
  by_cases hl : k < 17*P
  · have h := hy p (by unfold MixedInput.bands; omega) (k+3) (by unfold MixedInput.pitch; omega)
    rw [cables, ite_eq_left hl]
    refine ⟨h.lt,?_,h.depth⟩
    rw [h.eval, Expr.eval, Expr.eval, sources, ite_eq_left hl]
  · have hi : k-17*P < pad P := by unfold pad; omega
    let a := pin ⟨k-17*P,hi⟩ c d
    have h := hf a
    rw [cables, ite_eq_right hl]
    refine ⟨h.lt,?_,h.depth⟩
    change v.val (src a.val) = sources b f p c d k
    rw [h.eval, Expr.eval, sources, ite_eq_right hl]
    change f a = Encoding.Extra.extend f a.val
    rw [Encoding.Extra.extend, dite_eq_left a.isLt]

theorem mux_spec (hy : PanelWires v ρ z dep b panel) (hf : TapeWires v ρ z dep f src)
    (hp : p < 2*P) (c : Fin N) :
    Spec v z (muxB P N panel src p c) (cost P N) fun out =>
      Rep v ρ (z+cost P N) (dep+height P+1) (width P N) out
        (fun k => .lit ((cell b f p c).getLsbD k)) := by
  apply Spec.par (fun k a => Bit v ρ (z+cost P N) (dep+height P+1) a
    (.lit ((cell b f p c).getLsbD k)))
  intro k hk
  let d : Fin (width P N) := ⟨k,hk⟩
  have hr := sources_rep hy hf hp c d
  have hsel : Refs (17*P+17*P) (selector P) := RowLayout.clip_refs _ _
  have hm := hsel.models hr
  have ht := patch_spec (hm.mono (Nat.le_add_right z (k * slots (height P))) (Nat.le_refl _))
    (selector_height P)
  apply ht.map
  intro a ha
  have le := Nat.mul_le_mul_right (slots (height P)) hk
  rw [Nat.succ_mul] at le
  refine ⟨Nat.lt_of_lt_of_le ha.lt (by unfold cost; omega),?_,ha.depth⟩
  change v.val a = (cell b f p c).getLsbD d.val
  rw [cell, wordLE_at]
  exact ha.eval

#print axioms selector_height
#print axioms cell_eq
#print axioms mux_spec

end CCV.MixedSchedule.Route
