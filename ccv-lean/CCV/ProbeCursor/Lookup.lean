import CCV.ProbeCursor.Patch
import CCV.ProbeCursor.Wires
import CCV.ProbeCursor.Rows
import CCV.ProbeCursor.Target

namespace CCV.ProbeCursor
open IndexExpr RowCursor MixedCursor
open BuildCursor (E Plan val Models PinOK Table)

set_option autoImplicit false

def probe (m P k j e cut : E) (body : Term 3) (path : Route.Program) (src : E → E) : Plan E :=
  patchPlan (raw m P k) cut (cells m P k) (Route.term m P (k+1) j e body) (Route.predict P path) src

variable {z i : Nat}

/-- The row proof specifies the literal and every logical wire in the tree;
    the path proof identifies the external table argument for a single slot. -/
theorem probe_models (m P k j : E) {e cut : E} {body : Term 3} {path : Route.Program} {src : E → E}
    {b : Bool} {bound : Nat} {G : Route.Leaves (val z i P)} {A : Sharing.Bus}
    (he : val z i e = b.toNat) (hc : val z i cut = bound)
    (ht : ∀ r u, body.eval z (push u.val (push r.val (arg i))) = G r u)
    (hp : ∀ r u w (R : Fin (val z i P)) (U : Fin 17), val z i r = R.val → val z i u = U.val →
      Targets z i (MixedInput.inputs (val z i m) (val z i P) (val z i k+1)) w (path r u w) (G R U))
    (ha : ∀ t, t < MixedInput.inputs (val z i m) (val z i P) (val z i k+1) → A t = t)
    (hs : Table z i (PinOK z i) src A) :
    Models z i (PinOK z i) (probe m P k j e cut body path src)
      (Sharing.patch (MixedInput.height (val z i m) (val z i P) (val z i k+1))
        (Encoding.Circuit.clip bound
          (Route.tree (val z i m) (val z i P) (val z i k+1) (val z i j) b G)) A) := by
  rw [← hc]
  exact patch_models (raw := raw m P k) (cut := cut) (predict := Route.predict P path)
    (eval_cells m P k) (Route.eval_term m (k+1) j he ht) ha hs
    (fun w => Route.predict_ok (w := w) (j := val z i j) (b := b) hp)

def flag (m P k j : E) (c : Column) (p : Panel) : Plan E :=
  probe m P k j 0 (spanE m P (k+1)) (Rows.flag m P k (parent P k c))
    (Target.flag m P k) (cables m P k p)

def read (m P k j x y e : E) (p : Panel) (a : E → E) : Plan E :=
  probe m P k j e (boundE m P k) (Rows.read m P k x y) (Target.read m P k) (wires m P k p a)

theorem flag_models (m P k j : E) (c : Column) {p Q} (hn : 3 ≤ val z i k+1)
    (hp : PanelOK z i p Q) : Models z i (PinOK z i) (flag m P k j c p)
      (MixedInvRoute.flagB (val z i m) (val z i P) (val z i k) (val z i j) (c.eval z i) id Q) := by
  let t := (c.eval z i).parent (MixedSchedule.pad (val z i P)) (val z i k)
  have ht := Rows.eval_flag m P k (parent P k c) hn
  rw [eval_parent] at ht
  exact probe_models m P k j (e := 0) (b := false) (cut := spanE m P (k+1))
    (body := Rows.flag m P k (parent P k c)) (path := Target.flag m P k)
    (G := MixedProbe.localBit (val z i m) (0 : Fin (val z i k+1)) 0 (MixedInvRoute.hit t))
    rfl (eval_spanE m P (k+1) z (arg i)) ht (Target.flag_ok m P k t)
    (cables_raw _ _ _ Q) (cables_ok m P k hp)

theorem read_models (m P k j x y e : E) {p Q a A} {u v : Fin (val z i k+1)} {b : Bool}
    (_hn : 3 ≤ val z i k+1) (hx : val z i x = u.val) (hy : val z i y = v.val)
    (he : val z i e = b.toNat) (hp : PanelOK z i p Q) (ha : Table z i (PinOK z i) a A) :
    Models z i (PinOK z i) (read m P k j x y e p a)
      (MixedDigits.Dictionary.readB (val z i m) (val z i P) (val z i j) u v b id Q A) :=
  probe_models m P k j (cut := boundE m P k) (body := Rows.read m P k x y) (path := Target.read m P k)
    (G := MixedDigits.Dictionary.source (val z i m) u v) he (eval_boundE m P k z (arg i))
    (Rows.eval_read m P k x y hx hy) (Target.read_ok m P k u v)
    (wires_raw _ _ _ Q A) (wires_ok m P k hp ha)

def lookup : MixedCursor.Lookup where
  flag := flag
  read := read
  flag_models := flag_models
  read_models := read_models

#print axioms probe_models
#print axioms flag_models
#print axioms read_models
#print axioms lookup
end CCV.ProbeCursor
