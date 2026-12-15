import CCV.MixedHistory.Semantics

namespace CCV.MixedHistory
open Replay Generator IndexExpr FullGraph HistoryVerifier
open NamedCursor

def wordFactor (e d : Nat) :=
  Bootstrap.exponent (Packet.program e d) (selector e d) (Packet.rank e d)

/-- The address and gate controls do not depend on the dimensions. Both
    phases use the same parameter tape and the same word width. -/
def device (e d m P k : Nat) : Device :=
  let z := Packet.pack m P k
  ⟨(selector e d).pin.gen, Packet.gateGen e d, parameter z, wordFactor e d * sizeBits z,
    P, MixedInput.inputs m P (k+1), .binary⟩

theorem device_request (e d m P k : Nat) (q : Port) :
    (device e d m P k).request q =
      word (wordFactor e d * sizeBits (Packet.pack m P k)) (q.number*3 + q.tag) := rfl

def work (e d m P k : Nat) :=
  Bootstrap.work (Packet.program e d) (selector e d) (Packet.rank e d) (Packet.pack m P k)
    (d * FullGraph.order m P (k+1))

variable {e c d k P : Nat}

/-- Run the selector on the original request word. Its output word is
    passed directly to the replay machine, also for ill-formed tapes. -/
theorem runs (hn : 3 ≤ k+1) (hb : Budget e c) (hd : Depth c d) (m : Nat)
    {q : Port} (hq : q.Valid P) :
    let z := Packet.pack m P k
    let W := wordFactor e d * sizeBits z
    let D := d * FullGraph.order m P (k+1)
    let j := (route P (k+1) q).locate (pins hn e d m P)
    Packet.RunsAt (selector e d).pin.gen (Packet.gateGen e d) z W
      ((selector e d).pin.regs*W+1) ((Packet.program e d).body.regs*W+1) D
      (9 * work e d m P k + 16) (net hn e d m P) j (LayerCursor.Address.request q) := by
  have hg := Bootstrap.implements (Packet.program e d) (selector e d) (Packet.rank e d)
    (Packet.net_bound hn e d m P) (Packet.input_bound hn e d m P) (fun _ hi => Packet.gate hn hb d hi)
  obtain ⟨fi,fj,hf,_⟩ := Bootstrap.startup (Packet.program e d) (selector e d) (Packet.rank e d)
    (request_fit e d m k hq) (selector_eq hn e d m hq)
  have hj := (Packet.visible hn hb hd m (route P (k+1) q)).1
  have depth := BooleanGraph.bounded_depth _ hj
  refine ⟨hg,hj,⟨num_word fi,num_word fj⟩,hf,?_⟩
  intro xs
  exact Boot.evaluate (B := work e d m P k) hf hg xs hj (Nat.le_max_left ..)
    (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4 depth) _) (Nat.le_max_right ..))

theorem implements (hn : 3 ≤ k+1) (hb : Budget e c) (hd : Depth c d) (m P : Nat) :
    (device e d m P k).Implements (legal m P (k+1)) (work e d m P k) := by
  intro xs hx
  refine ⟨reply hn e d m P xs, ?_, legal_iff hn hb hd hx⟩
  intro q hq
  exact ⟨_, (runs hn hb hd m (P := P) (q := q) hq).run xs⟩

def registerFactor (e d : Nat) :=
  max (selector e d).pin.regs ((Packet.program e d).body.regs+1) * wordFactor e d + 1

private theorem registers (a : MuxCursor.Code) (addr : Expr 1) (r z D : Nat) :
    Bootstrap.work a addr r z D ≤
      (max addr.pin.regs (a.body.regs+1) * Bootstrap.exponent a addr r + 1) * sizeBits z + 4*D := by
  have hf := Nat.mul_le_mul_right (Bootstrap.width a addr r z)
    (Nat.le_max_left addr.pin.regs (a.body.regs+1))
  have hg := Nat.mul_le_mul_right (Bootstrap.width a addr r z)
    (Nat.le_max_right addr.pin.regs (a.body.regs+1))
  rw [Nat.add_mul, Nat.one_mul] at hg
  have hp : 0 < sizeBits z := Nat.succ_pos _
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc _ (Bootstrap.exponent a addr r), Bootstrap.work]
  unfold Bootstrap.width at hf hg ⊢
  omega

theorem work_le (e d m P k : Nat) :
    work e d m P k ≤ registerFactor e d * sizeBits (Packet.pack m P k) +
      4 * (d * FullGraph.order m P (k+1)) :=
  registers (Packet.program e d) (selector e d) (Packet.rank e d) _ _

#print axioms device_request
#print axioms runs
#print axioms implements
#print axioms work_le

end CCV.MixedHistory
