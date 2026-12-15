import CCV.MuxCursor.Code
import CCV.NamedGraph.Roots

namespace CCV.NamedCursor.Bootstrap
open NamedGraph IndexExpr Replay Registers Generator

variable (a : MuxCursor.Code) (addr : Expr 1) (r : Nat)

/-- One word size for the logical request, the address result, and all gate queries. -/
def exponent := max (addr.pin.exponent r) a.exponent
def width (z : Nat) := exponent a addr r * sizeBits z

def work (z D : Nat) :=
  let W := width a addr r z
  max (addr.pin.regs*W+1) (W+(a.body.regs*W+1)+4*D)

theorem fits (z : Nat) :
    let W := width a addr r z
    z < 2^W ∧ (z+2)^r ≤ 2^W := by
  have he : addr.pin.exponent r ≤ exponent a addr r := Nat.le_max_left ..
  have hr : r ≤ addr.pin.exponent r := Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)
  exact ⟨param_fits z (Nat.lt_of_lt_of_le a.positive (Nat.le_max_right ..)),
    Expr.fit_degree z (Nat.le_trans hr he)⟩

variable {z i u : Nat}

/-- The compiled address control writes the root word itself, without a
    change of width or an external conversion between the two phases. -/
theorem startup (hi : i < (z+2)^r) (ha : addr.eval z (arg i) = u) :
    let W := width a addr r z
    let M := addr.pin.gen
    let init := M.start (parameter z) none (word W i)
    let done := M.stop .inp (word W u)
    i < 2^W ∧ u < 2^W ∧ Run M.step M.cost (addr.pin.regs*W+1) init done ∧
      ∃ t, Run.iter M.step init t = some done ∧ Run.peak M.step M.cost init t = addr.pin.regs*W+1 := by
  intro W M init done
  have he : addr.pin.exponent r ≤ exponent a addr r := Nat.le_max_left ..
  have hd : addr.degree r ≤ addr.pin.exponent r := Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..)
  obtain ⟨hz,hfit⟩ := fits a addr r z
  have fi := Nat.lt_of_lt_of_le hi hfit
  have fu := (addr.small_of_bound r z (arg i) (fun _ => hi) (Expr.fit_degree z (Nat.le_trans hd he))).lt
  rw [ha] at fu
  have load : Yields z W addr.pin.query (start addr.pin.src i) (.inp u) := by
    rw [← ha]
    exact addr.pin.at_id r he hi
  refine ⟨fi,fu,load.root_run fi hz (Nat.le_refl _),?_⟩
  exact Yields.exact_peak (p := parameter z) (a := addr.pin.query) (j := addr.pin.src)
    (g := .inp u) (by rwa [parameter_value]) fi (by rwa [parameter_value]) none

/-- Lift a per-gate loop proof to a single implementation at the common
    width. The loop's own radius need not dominate the graph-size exponent. -/
theorem implements {d : Dag} (hg : d.size ≤ (z+2)^r) (hx : d.inputs ≤ (z+2)^r)
    (spec : ∀ j, j < d.size → a.Spec z j (d.gate j)) :
    let W := width a addr r z
    Implements a.gen (parameter z) d W (a.body.regs*W+1) := by
  obtain ⟨hz,hfit⟩ := fits a addr r z
  apply Query.implements (a := a.body.query) (j := a.body.src)
    (Nat.le_trans hg hfit) (Nat.le_trans hx hfit)
  · rwa [parameter_value]
  intro j hj
  rw [parameter_value]
  exact (spec j hj).yields (Nat.le_max_right ..)

variable {m w n s : Nat}

/-- Physical replay runs on `raw`; only the observed value is transferred
    to the corresponding output of `net`. Their gate numbers may differ. -/
theorem run (target : Bool) (xs : List Bool)
    (hg : (raw m w n s).size ≤ (z+2)^r) (hx : (raw m w n s).inputs ≤ (z+2)^r)
    (spec : ∀ j, j < (raw m w n s).size → a.Spec z j ((raw m w n s).gate j))
    (hi : Roots.request m w n s target < (z+2)^r)
    (ha : addr.eval z (arg (Roots.request m w n s target)) = Roots.address m w n s target) :
    let W := width a addr r z
    let B := work a addr r z (limit m w n s)
    let init := Boot.start addr.pin.gen a.gen (parameter z) (word W (Roots.request m w n s target))
    let v := (net m w n s).eval xs (if target then result m w n s else flag m w n s)
    Run (Boot.next (parameter z) xs) Boot.live B init
      (.eval (final a.gen (word W (Roots.address m w n s target)) v)) := by
  obtain ⟨hu,hd,hv⟩ := Roots.visible m w n s target
  dsimp only
  rw [← hv xs]
  exact Boot.run (startup a addr r hi ha).2.2.1 (implements a addr r hg hx spec) xs hu
    (Nat.le_max_left ..)
    (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4 hd) _) (Nat.le_max_right ..))

theorem evaluate (target : Bool) (xs : List Bool)
    (hg : (raw m w n s).size ≤ (z+2)^r) (hx : (raw m w n s).inputs ≤ (z+2)^r)
    (spec : ∀ j, j < (raw m w n s).size → a.Spec z j ((raw m w n s).gate j))
    (hi : Roots.request m w n s target < (z+2)^r)
    (ha : addr.eval z (arg (Roots.request m w n s target)) = Roots.address m w n s target) :
    let W := width a addr r z
    let B := work a addr r z (limit m w n s)
    let init := Boot.start addr.pin.gen a.gen (parameter z) (word W (Roots.request m w n s target))
    let v := (net m w n s).eval xs (if target then result m w n s else flag m w n s)
    ∃ t, Run.iter (Boot.next (parameter z) xs) init t =
        some (.eval (final a.gen (word W (Roots.address m w n s target)) v)) ∧
      Run.peak (Boot.next (parameter z) xs) Boot.live init t ≤ B ∧
      Boot.workspace (parameter z) xs init t ≤ 9*B+16 :=
  Registers.workspace (run a addr r target xs hg hx spec hi ha)

#print axioms fits
#print axioms startup
#print axioms implements
#print axioms run
#print axioms evaluate

end CCV.NamedCursor.Bootstrap
