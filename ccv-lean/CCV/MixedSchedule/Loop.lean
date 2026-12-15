import CCV.MixedSchedule.InitialGraph
import CCV.MixedSchedule.Outputs
import CCV.MixedSchedule.Execute
import CCV.MixedInput.Front

namespace CCV.MixedSchedule.Loop

open Sharing Words
open Encoding.Extra.Mixed (Data)
open MixedInput (inputs ok assembled)
open Route (PanelWires TapeWires)

/-- A fixed-stride, relocatable binary pass. The only data available at
    construction time are wire numbers, dimensions and the stage index. -/
structure Pass where
  emit : Nat → Bus → RowLayout.Grid → Bus → Build Bus
  size : Nat
  delay : Nat

variable {m P a j z d : Nat} (hn : 3 ≤ a+1) (q : Pass)
    {b : Data m P (a+1)} {v : Trace} {panel : RowLayout.Grid}

def next (b : Data m P (a+1)) (j : Nat) (u : Tape P (a+1)) :=
  save P (reference hn P j (assembled b) (load u))

/-- No guarantee is needed about numerical values on rejected records.
    All inputs must still receive a safe graph and bounded output wires. -/
def Implements (m P : Nat) :=
  ∀ {v : Trace} {b : Data m P (a+1)} {z d j : Nat} {x y : Bus} {panel : RowLayout.Grid}
      {u : Tape P (a+1)}, j < stages P →
    Rep v b.env z d (inputs m P (a+1)) x Expr.var →
    PanelWires v b.env z d b panel → TapeWires v b.env z d u y →
    Spec v z (q.emit j x panel y) q.size fun out =>
      ∃ w : Tape P (a+1), TapeWires v b.env (z+q.size) (d+q.delay) w out ∧
        (ok b = true → AtStage hn P j (assembled b) (load u) →
        (∀ i, (assembled b).length ≤ i → load u i = Spin.Coordinates.encode (Spin.scalar 0)) →
          w = next hn b j u)

def roundsB (m P : Nat) (panel : RowLayout.Grid) : Nat → Build Bus
  | 0 => Startup.bankB hn m P
  | j+1 => seqB (roundsB m P panel j) (q.emit j id panel)

def size (m P N j : Nat) := Boot.count m P N + j*q.size
def delay (m P N j : Nat) := Boot.depth m P N + j*q.delay

def Tracks (v : Trace) (z d : Nat) (b : Data m P (a+1)) (j : Nat) (out : Bus) : Prop :=
  ∃ f : Tape P (a+1), TapeWires v b.env z d f out ∧
    (ok b = true → f = frame hn (defaultTick P (a+1)) b j)

theorem tick_ok (P : Nat) : CorrectTick hn (defaultTick P (a+1)) := default_certified P (a+1) hn

theorem rounds_spec (hq : Implements hn q m P) (hj : j ≤ stages P)
    (hx : Rep v b.env (inputs m P (a+1)) 0 (inputs m P (a+1)) id Expr.var)
    (hz : inputs m P (a+1) ≤ z) (hy : PanelWires v b.env z d b panel) :
    Spec v z (roundsB hn q m P panel j) (size q m P (a+1) j)
      (Tracks hn v (z+size q m P (a+1) j) (d+delay q m P (a+1) j) b j) := by
  induction j with
  | zero =>
    simp only [roundsB, size, delay, Nat.zero_mul, Nat.add_zero]
    apply (Startup.bank_spec hn (b := b) hx hz).map
    exact fun _ h => ⟨_, h.mono (Nat.le_refl _) (Nat.le_add_left _ _), fun ha => Startup.delivered_eq hn ha⟩
  | succ j ih =>
    have hsz : size q m P (a+1) (j+1) = size q m P (a+1) j + q.size := by
      rw [size, Nat.succ_mul, ← Nat.add_assoc]; rfl
    have hd : delay q m P (a+1) (j+1) = delay q m P (a+1) j + q.delay := by
      rw [delay, Nat.succ_mul, ← Nat.add_assoc]; rfl
    have le : j ≤ stages P := Nat.le_of_lt hj
    rw [roundsB, hsz, hd, ← Nat.add_assoc z, ← Nat.add_assoc d]
    refine Spec.seq (ih le) ?_
    rintro out ⟨u,hu,he⟩
    apply (hq hj (hx.mono (Nat.le_trans hz (Nat.le_add_right _ _)) (Nat.zero_le _))
      (hy.mono (Nat.le_add_right _ _) (Nat.le_add_right _ _)) hu).map
    rintro r ⟨w,hw,hstep⟩
    refine ⟨w,hw,?_⟩
    intro ha
    have h := he ha
    subst u
    have ht := tick_ok hn P
    have hs := old_stage hn ht ha le
    have hz := fun i hi => old_outside hn ht ha le (i := i) hi
    exact (hstep ha hs hz).trans (ht j _ _ hj (row_capacity ha) hs hz).symm

#print axioms tick_ok
#print axioms rounds_spec

end CCV.MixedSchedule.Loop
