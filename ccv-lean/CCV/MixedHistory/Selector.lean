import CCV.FullGraph.Answers
import CCV.HistoryVerifier.Device

namespace CCV.MixedHistory
open IndexExpr FullGraph
open LayerCursor.Address (request)
open MixedRoots (Root)

variable {m P k : Nat} {q : Port}

/-- The verifier numbers physical slots, not the indicator wires of a
    plane value. Only valid requests will be sent to the machine. -/
def route (P N : Nat) : Port → Root P N
  | .flag => .flag
  | .present p => if h : p < 2*P then .kind ⟨p,h⟩ (some .bit) else .flag
  | .value p => if h : p < 2*P then .value ⟨p,h⟩ (some (.bit true)) else .flag

/-- Compute the mixed request in the address program itself. The only
    variable is the verifier request, and `atoms` is read from the packet. -/
def recode : Expr 1 :=
  let tag := Expr.idNo % 3
  let row := Expr.idNo / 3
  .iteLt tag 1 0 (row * (Packet.atoms.wk + 1 + 7) + (.iteLt tag 2 1 4 : Expr 1) + 1)

theorem recode_eq (m k : Nat) (hq : q.Valid P) :
    recode.eval (Packet.pack m P k) (arg (request q)) = Packet.request (route P (k+1) q) := by
  obtain ⟨hp,ht⟩ := Sharing.lane_unpack q.number q.tag_lt
  have hk := (Packet.wk Packet.atoms (Packet.pack m P k) (request q)).trans
    (Packet.decode m P k).2.2
  change (if request q % 3 < 1 then 0 else request q / 3 *
    (BuildCursor.val (Packet.pack m P k) (request q) Packet.atoms.wk + 1 + 7) +
    (if request q % 3 < 2 then 1 else 4) + 1) = _
  rw [hk, request, hp, ht]
  cases q with
  | flag => rfl
  | present p | value p => rw [route, dite_eq_left (show p < 2*P from hq)]; rfl

def selector (e d : Nat) : Expr 1 := (Packet.selector e d).subst (fun _ => recode)

theorem selector_eq (hn : 3 ≤ k+1) (e d m : Nat) (hq : q.Valid P) :
    (selector e d).eval (Packet.pack m P k) (arg (request q)) =
      (route P (k+1) q).locate (pins hn e d m P) := by
  rw [selector, Expr.eval_subst, recode_eq m k hq]
  exact Packet.selector_eq hn e d m _

theorem request_fit (e d m k : Nat) (hq : q.Valid P) :
    request q < (Packet.pack m P k + 2)^Packet.rank e d := by
  apply Nat.lt_of_le_of_lt _ (Packet.request_fit e d m (route P (k+1) q))
  cases q with
  | flag => exact Nat.le_refl _
  | present p =>
    rw [route, dite_eq_left (show p < 2*P from hq)]
    change p*3+1 ≤ p*(k+1+7)+1+1
    have := Nat.mul_le_mul_left p (show 3 ≤ k+1+7 by omega)
    omega
  | value p =>
    rw [route, dite_eq_left (show p < 2*P from hq)]
    change p*3+2 ≤ p*(k+1+7)+4+1
    have := Nat.mul_le_mul_left p (show 3 ≤ k+1+7 by omega)
    omega

#print axioms recode_eq
#print axioms selector_eq
#print axioms request_fit

end CCV.MixedHistory
