import CCV.FullGraph.Depth
import CCV.FullGraph.Shape
import CCV.LayerCursor.Packed

namespace CCV.FullGraph.Packet
open IndexExpr Replay
open IndexExpr.Shape (dim)
open MixedRoots (scale)

def pack (m P k : Nat) := LayerCursor.Packed.pack (scale m P (k+1)+2) m P k 0
def external := LayerCursor.Packed.shape.w
def records := LayerCursor.Packed.shape.n
def atoms := LayerCursor.Packed.shape.m

theorem digits (m P k : Nat) :
    let b := scale m P (k+1)+2
    m < b ∧ P < b ∧ k < b ∧ 0 < b := by
  have h := MixedRoots.Request.digits (P := P) (k := k) m .size
  exact ⟨h.1,h.2.1,h.2.2.1,by omega⟩

theorem decode (m P k : Nat) :
    let z := pack m P k
    dim external z = m ∧ dim records z = P ∧ dim atoms z = k := by
  obtain ⟨hm,hp,hk,hu⟩ := digits m P k
  obtain ⟨ha,hb,hc,_⟩ := LayerCursor.Packed.unpack hm hp hk hu
  exact ⟨ha,hb,hc⟩

theorem range (m P k : Nat) :
    let L := scale m P (k+1)
    L+2 ≤ pack m P k ∧ pack m P k+2 ≤ (L+2)^6 := by
  intro L
  let b := L+2
  obtain ⟨hm,hp,hk,hu⟩ := digits m P k
  have hb : 2 ≤ b := by unfold b; omega
  have lo {x y : Nat} (hx : b ≤ x) : b ≤ x*b+y :=
    Nat.le_trans hx (Nat.le_trans (Nat.le_mul_of_pos_right x hu) (Nat.le_add_right ..))
  have hi := Sharing.lane_bound (Sharing.lane_bound (Sharing.lane_bound
    (show b*b+m < (b+1)*b by rw [Nat.succ_mul b b]; exact Nat.add_lt_add_left hm _) hp) hk) hu
  have h : (b+1)*b*b*b*b+1 ≤ b^6 := by
    have hw : b+1+1 ≤ b*b := Nat.le_trans (by omega) (Nat.mul_le_mul_left b hb)
    have hr := Nat.mul_le_mul_right (b^4) hw
    rw [Nat.succ_mul (b+1)] at hr
    have h1 : 0 < b^4 := Nat.pow_pos hu
    rw [show b^6 = b*b*b^4 by rw [show 6 = 2+4 by decide,Nat.pow_add,Nat.pow_two]]
    apply Nat.le_trans _ hr
    simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,← Nat.mul_assoc] at h1 ⊢
    exact Nat.add_le_add_left h1 _
  exact ⟨lo (lo (lo (lo (Nat.le_refl _)))),Nat.le_trans (Nat.succ_le_succ hi) h⟩

theorem short (m P k : Nat) : sizeBits (pack m P k) ≤ 6 * sizeBits (scale m P (k+1)) := by
  apply (Nat.log2_lt (by omega : pack m P k+2 ≠ 0)).mpr
  rw [Nat.mul_comm,Nat.pow_mul]
  exact Nat.lt_of_le_of_lt (range m P k).2 (Nat.pow_lt_pow_left Nat.lt_log2_self (by decide))

def M := Form.ofExpr external
def Y := Form.ofExpr records
def K := Form.ofExpr atoms
def span (e : Nat) := (FullGraph.Shape.size e M Y K).term
def base := (Y+(K+1)).greatest (MixedRoots.Front.inputs M Y (K+1))
def ceiling (d : Nat) := (Form.const d * Sizes.blocks Y *
  Form.ofExpr (((base+2).log + 1).term.powC 4)).term

variable {k : Nat} (hn : 3 ≤ k+1)

theorem span_eq (e m P : Nat) : dim (span e) (pack m P k) = (graph hn e m P).size := by
  let z := pack m P k
  have hm : M.val z (fun _ => 0) = m := (decode m P k).1
  have hp : Y.val z (fun _ => 0) = P := (decode m P k).2.1
  have hk : K.val z (fun _ => 0) = k := (decode m P k).2.2
  have he : dim (span e) z = offset e (M.val z (fun _ => 0)) (Y.val z (fun _ => 0))
      (K.val z (fun _ => 0)) + MixedOut.totalN (Y.val z (fun _ => 0)) (K.val z (fun _ => 0)+1) :=
    (FullGraph.Shape.size e M Y K).spec z (fun _ => 0)
  rw [hm,hp,hk] at he
  exact he.trans (graph_size hn e m P).symm

theorem base_eq (m P k : Nat) : base.val (pack m P k) (fun _ => 0) = scale m P (k+1) := by
  change max (dim records (pack m P k) + (dim atoms (pack m P k)+1))
    (MixedInput.inputs (dim external (pack m P k)) (dim records (pack m P k)) (dim atoms (pack m P k)+1)) = _
  obtain ⟨hm,hp,hk⟩ := decode m P k
  rw [hm,hp,hk]; rfl

theorem ceiling_eq (d m P k : Nat) : dim (ceiling d) (pack m P k) = d * order m P (k+1) := by
  let z := pack m P k
  let w := (base+2).log + 1
  have hw : w.term.eval z (fun _ => 0) = sizeBits (scale m P (k+1)) := by
    rw [w.spec]
    exact congrArg sizeBits (base_eq m P k)
  have he := (Form.const d * Sizes.blocks Y * Form.ofExpr (w.term.powC 4)).spec z (fun _ => 0)
  refine he.trans ?_
  change d * Capacity.blocks (dim records z) * (w.term.powC 4).eval z (fun _ => 0) = _
  rw [Expr.eval_powC,hw,show dim records z = P from (decode m P k).2.1,Nat.mul_assoc]
  rfl

#print axioms decode
#print axioms range
#print axioms short
#print axioms span_eq
#print axioms ceiling_eq

end CCV.FullGraph.Packet
