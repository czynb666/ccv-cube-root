import CCV.MixedBoot.Pool

namespace CCV.MixedBoot.Total

open Sharing Words MixedSchedule
open MixedSchedule.Route (TapeWires)
open MixedInput (inputs)
open Encoding.Extra.Mixed (Data)

variable {m P N a z d : Nat} {v : Trace} {src : Bus} {out : Nat → Bus} (hn : 3 ≤ a+1)
    {b : Data m P (a+1)}

def pickN (m P N : Nat) := coords P N * width P N * slots (Boot.fieldDepth m P N)

def pickB (m P N : Nat) (src : Bus) (out : Nat → Bus)
    (k : Fin (coords P N * width P N)) : Build Nat :=
  let r := MixedSchedule.splitAt (u := coords P N) (v := width P N) k
  let q := MixedSchedule.splitAt (u := pad P) (v := N) r.1
  patch (Boot.fieldDepth m P N) (selector m N q.1) (wires m P N src out q.2 r.2)

def gatherB (m P N : Nat) (src : Bus) (out : Nat → Bus) : Build Bus :=
  batch (slots (Boot.fieldDepth m P N)) 0 (pickB m P N src out)

theorem gather_spec (hx : Rep v b.env z d (inputs m P (a+1)) src Expr.var)
    (hp : Pool hn m P v b.env z d out) :
    Spec v z (gatherB m P (a+1) src out) (pickN m P (a+1))
      (TapeWires v b.env (z+pickN m P (a+1)) (d+Boot.fieldDepth m P (a+1)+1)
        (send (Boot.bank hn b))) := by
  let h := Boot.fieldDepth m P (a+1)
  apply batch_spec 0 (fun k u => Bit v b.env (z+pickN m P (a+1)) (d+h+1) u
    (.lit (send (Boot.bank hn b) k)))
  intro k
  let r := MixedSchedule.splitAt (u := coords P (a+1)) (v := width P (a+1)) k
  let q := MixedSchedule.splitAt (u := pad P) (v := a+1) r.1
  have hw := wires_rep hn hx hp q.2 r.2
  have hr : Refs (inputs m P (a+1)+P*17) (selector m (a+1) q.1) := RowLayout.clip_refs _ _
  have p := patch_spec ((hr.models hw).mono (Nat.le_add_right z (k.val*slots h)) (Nat.le_refl d))
    (selector_depth m (a+1) q.1)
  apply p.map
  intro u hu
  exact ⟨Nat.lt_of_lt_of_le hu.lt (batch_end (k := k) (slots h) z),
    hu.eval.trans (select_bank hn b q.1 q.2 r.2), hu.depth⟩

def gates (m P N : Nat) := if P = 0 then 1 else poolN m P N + pickN m P N
def depth (m P N : Nat) := if P = 0 then 0 else poolD m P N + Boot.fieldDepth m P N + 1

/-- Rounding *before* address selection implements the literal disjunction in
    `Boot.bank`, even when invalid records prevent a unique address proof. -/
def bankB (m P : Nat) (src : Bus) : Build Bus :=
  if P = 0 then MixedBoot.bankB hn m P src
  else seqB (poolB hn m P src) (gatherB m P (a+1) src)

theorem bank_spec (hx : Rep v b.env z d (inputs m P (a+1)) src Expr.var) :
    Spec v z (bankB hn m P src) (gates m P (a+1))
      (TapeWires v b.env (z+gates m P (a+1)) (d+depth m P (a+1)) (send (Boot.bank hn b))) := by
  rw [bankB, gates, depth]
  split
  next he =>
    subst P
    have h := raw_spec hn (m := m) (P := 0) hx
    have e : evalTape hn m 0 b.env = send (Boot.bank hn b) := by
      funext k
      simp [evalTape, Boot.empty, send]
    rw [e] at h
    exact h
  next =>
    rw [← Nat.add_assoc z, ← Nat.add_assoc d, ← Nat.add_assoc d]
    refine Spec.seq (pool_spec hn hx) ?_
    intro u hu
    exact gather_spec hn (hx.mono (Nat.le_add_right _ _) (Nat.le_add_right _ _)) hu

#print axioms gather_spec
#print axioms bank_spec

end CCV.MixedBoot.Total
