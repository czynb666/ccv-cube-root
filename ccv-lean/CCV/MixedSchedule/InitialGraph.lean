import CCV.MixedSchedule.Boot
import CCV.MixedSchedule.Driver
import CCV.MixedSchedule.Route

namespace CCV.MixedSchedule.Startup

open Sharing Words Encoding.Extra.Mixed
open MixedInput (inputs ok)
open Route (TapeWires)

variable {P m a z : Nat} (hn : 3 ≤ a+1) {b : Data m P (a+1)} {v : Trace}

/-- Reindex the output addresses of the boot DAG; no gates are added. -/
def bankB (m P : Nat) : Build Bus := fun z =>
  let r := Boot.plan hn m P z
  let w := width P (a+1)
  ⟨r.size, r.gate, fun k => r.out (k/w/(a+1)) (k/w%(a+1)) (k%w)⟩

def delivered (b : Data m P (a+1)) : Tape P (a+1) :=
  send (Boot.generated hn m P (List.ofFn b.bits))

theorem bank_spec (hx : Rep v b.env (inputs m P (a+1)) 0 (inputs m P (a+1)) id Expr.var)
    (hz : inputs m P (a+1) ≤ z) :
    Spec v z (bankB hn m P) (Boot.count m P (a+1))
      (TapeWires v b.env (z+Boot.count m P (a+1)) (Boot.depth m P (a+1)) (delivered hn b)) := by
  intro he
  obtain ⟨sz,hs,hout⟩ := Boot.plan_spec hn hx hz he
  refine ⟨sz,hs,?_⟩
  intro k
  let q := splitAt (u := coords P (a+1)) (v := width P (a+1)) k
  let r := splitAt (u := pad P) (v := a+1) q.1
  have h := hout r.1 r.2 q.2 q.2.isLt
  refine ⟨h.lt,h.eval.trans ?_,h.depth⟩
  have eq := ((Boot.compiled hn m P (List.ofFn b.bits)).2.2.2 r.1 r.2 _ q.2.isLt).2.2
  rw [MixedInput.input_eq] at eq
  change _ = (Boot.generated hn m P (List.ofFn b.bits) r.1 r.2).getLsbD q.2.val
  rw [Boot.generated, Boot.word_bit _ q.2.isLt]
  exact eq.symm

theorem delivered_eq (ha : ok b = true) : delivered hn b = send (Boot.bank hn b) := by
  rw [delivered, Boot.generated_bank hn b ha]

theorem initial (ha : ok b = true) : load (delivered hn b) =
    Slots.Mix.initial hn (MixedInput.assembled b) (grid P (a+1)) := by
  rw [delivered_eq hn ha, load, take_send, boot_receive hn ha]

#print axioms bank_spec
#print axioms delivered_eq
#print axioms initial

end CCV.MixedSchedule.Startup
