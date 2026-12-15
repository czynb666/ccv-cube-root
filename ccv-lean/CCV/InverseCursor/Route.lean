import CCV.InverseCursor.Address
import CCV.MixedCursor.Step
import CCV.SeedCursor.Back

namespace CCV.InverseCursor
open BuildCursor MixedCursor IndexExpr
open StageCursor (Cols ColsOK)
open SeedCursor (unitWire unitWire_ok)
open SeedCursor.Layout (wide scaleBit wide_eq scaleBit_eq)
open Sharing (parB treeUnit chooseB chooseN)

set_option autoImplicit false

variable {z i : Nat} (a : StageCursor.Alu)

/-- Only the scalar lane has a set bit in the fallback word. Other lanes
    place it at W, preserving the literal alias even beyond the word. -/
private def protectedWords (W p k r flag : E) (x : Wire) (lo hi : E) : Plan Cols :=
  tabulate (k+1) (Sizes.choose (.ofExpr W)).term fun c =>
    a.choose W flag (MixedCursor.split W x (r*(k+1)+c)) (unitWire (.iteLt c 1 p W) lo hi)

private theorem protectedWords_models (W p k r flag : E) {x X} (hx : BusOK z i x X) (lo hi : E) :
    Models z i (ColsOK z i) (protectedWords a W p k r flag x lo hi)
      (parB (val z i k+1) (chooseN (val z i W)) fun c =>
        chooseB (val z i W) (val z i flag)
          (MixedBridge.wordsIn (val z i W) X (MixedBridge.lane (val z i k) (val z i r) c))
          (treeUnit (val z i lo) (val z i hi) (if c = 0 then val z i p else val z i W))) := by
  have hs : val z i (Sizes.choose (.ofExpr W)).term = chooseN (val z i W) :=
    (Sizes.choose (.ofExpr W)).spec z (arg i)
  unfold protectedWords
  rw [← hs]
  refine tabulate_models (fun c => ?_) (fun _ _ _ => (Sharing.chooseB_size ..).trans hs.symm)
  have he : val z i (.iteLt c 1 p W) = (if val z i c = 0 then val z i p else val z i W) := by
    change (if val z i c < 1 then val z i p else val z i W) = _
    simp only [Nat.lt_one_iff]
  rw [← he]
  exact a.choose_models W flag (split_ok W hx (r*(k+1)+c)) (unitWire_ok _ lo hi z i)

def safe (P k r flag : E) (x : Wire) : Plan Cols :=
  chain (literal false) fun lo => chain (literal true) fun hi =>
  protectedWords a (wide P k) (scaleBit P k) k r flag x lo hi

theorem safe_models (P k r flag : E) {x X} (hx : BusOK z i x X) :
    Models z i (ColsOK z i) (safe a P k r flag x)
      (MixedInvRoute.safeB (val z i P) (val z i k) (val z i r) (val z i flag) X) := by
  dsimp only [safe, MixedInvRoute.safeB]
  rw [← wide_eq P k z i, ← scaleBit_eq P k z i]
  refine (literal_models z i false).chain fun lo L hl => ?_
  refine (literal_models z i true).chain fun hi H hh => ?_
  rw [← show val z i lo = L from hl, ← show val z i hi = H from hh]
  exact protectedWords_models a _ _ _ _ _ hx lo hi

variable (f : Fractions)

def finish (P k t j c : E) (q : Column) (flag : E) (o : Outputs) : Plan Fraction :=
  let n := capacity P
  f.select (prec P k) flag (port n k t (j%n) c q o) o.zero

theorem finish_models (P k t j c : E) (q : Column) (flag : E) {o}
    {O : MixedKernel.Table (val z i k)} (ho : OutputsOK z i o O) :
    Models z i (FractionOK z i) (finish f P k t j c q flag o)
      (MixedInvRoute.finishB (val z i P) (val z i t) (val z i j) (val z i c)
        (q.eval z i) (val z i flag) O) := by
  unfold MixedInvRoute.finishB MixedInvRoute.maskB
  rw [← val_prec z i P k, ← val_capacity z i P]
  exact f.select_models (prec P k) flag (port_ok (capacity P) k t (j%capacity P) c q ho) ho.zero

variable (M : Matrices) (G : Grids)

def kernel (P k t j c : E) (q : Column) (flag : E) (x : Wire) : Plan Fraction :=
  chain (safe a P k (parent (capacity P) k q) flag x) fun w =>
  chain (stage M G P k w) (finish f P k t j c q flag)

theorem kernel_models (P k t j c : E) (q : Column) (flag : E) {x X} (hx : BusOK z i x X) :
    Models z i (FractionOK z i) (kernel a f M G P k t j c q flag x)
      (MixedInvRoute.kernelB (val z i P) (val z i k) (val z i t) (val z i j) (val z i c)
        (q.eval z i) (val z i flag) X) := by
  have hw := safe_models a P k (parent (capacity P) k q) flag hx
  rw [val_parent, val_capacity] at hw
  unfold kernel MixedInvRoute.kernelB
  refine hw.chain fun _ _ h => ?_
  exact (stage_models M G P k h).chain fun _ _ ho => finish_models f P k t j c q flag ho

def empty : Plan Fraction :=
  chain (literal false) fun lo => chain (literal true) fun hi => skip ⟨lo.wk,unitWire 0 lo hi⟩

theorem empty_models (z i : Nat) : Models z i (FractionOK z i) empty MixedInvRoute.emptyB := by
  unfold empty MixedInvRoute.emptyB
  refine (literal_models z i false).chain fun lo L hl => ?_
  refine (literal_models z i true).chain fun hi H hh => ?_
  rw [← show val z i lo = L from hl, ← show val z i hi = H from hh]
  exact skip_models ⟨fun t => wk z i t lo, unitWire_ok 0 lo hi z i⟩

/-- Branch on capacity in the index language, without allocating a test gate. -/
private def byCapacity (P : E) (p : Plan Fraction) : Plan Fraction := fun b =>
  let l := empty b
  let r := p b
  ⟨.iteLt P 1 l.size r.size, pick P 1 l.out r.out,
    fun j h => dispatch P 1 (l.emit j h) (r.emit j h)⟩

private theorem byCapacity_models (P : E) {p X} (hp : Models z i (FractionOK z i) p X) :
    Models z i (FractionOK z i) (byCapacity P p) (if val z i P = 0 then MixedInvRoute.emptyB else X) := by
  intro b
  have hl := empty_models z i b
  have hr := hp b
  have hP : val z i P = 0 ↔ val z i P < val z i 1 := Nat.lt_one_iff.symm
  simp only [hP]
  refine ⟨?_, pick_ok P 1 ?_ ?_, ?_⟩
  · change (if val z i P < val z i 1 then val z i (empty b).size else val z i (p b).size) = _
    split
    · exact hl.size
    · exact hr.size
  · intro h
    rw [ite_eq_left h]
    exact hl.out
  · intro h
    rw [ite_eq_right h]
    exact hr.out
  · intro j r hi hj
    apply dispatch_spec
    · intro h
      rw [ite_eq_left h] at hj ⊢
      exact hl.gate _ _ hi hj
    · intro h
      rw [ite_eq_right (Nat.not_lt.mpr h)] at hj ⊢
      exact hr.gate _ _ hi hj

variable (L : Lookup)

def route (m P k t j c : E) (q : Column) (p : Panel) (x : Wire) : Plan Fraction :=
  byCapacity P (chain (L.flag m P k j q p) fun flag => kernel a f M G P k t j c q flag x)

theorem route_models (m P k t j c : E) (q : Column) {p Q x X} (hn : 3 ≤ val z i k+1)
    (hp : PanelOK z i p Q) (hx : BusOK z i x X) :
    Models z i (FractionOK z i) (route a f M G L m P k t j c q p x)
      (MixedInvRoute.routeB (val z i m) (val z i P) (val z i k) (val z i t)
        (val z i j) (val z i c) (q.eval z i) id Q X) := by
  unfold route MixedInvRoute.routeB
  refine byCapacity_models P ((L.flag_models m P k j q hn hp).chain fun flag F hf => ?_)
  rw [← show val z i flag = F from hf]
  exact kernel_models a f M G P k t j c q flag hx

#print axioms safe_models
#print axioms finish_models
#print axioms kernel_models
#print axioms empty_models
#print axioms route_models

end CCV.InverseCursor
