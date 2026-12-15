import CCV.ProbeCursor.Trail
import CCV.RowCursor.Code
import CCV.PanelCursor.Clip
import CCV.BuildCursor.Core

namespace CCV.ProbeCursor
open IndexExpr Registers RowCursor Encoding.Circuit BuildCursor

set_option autoImplicit false

namespace Plug

def wire (raw pin j : Nat) := if j < raw then j else pin

def tree (raw pin : Nat) : Words.Expr → Words.Expr
  | .lit c => .lit c
  | .var j => .var (wire raw pin j)
  | .not a => .not (tree raw pin a)
  | .and a b => .and (tree raw pin a) (tree raw pin b)
  | .or a b => .or (tree raw pin a) (tree raw pin b)
  | .xor a b => .xor (tree raw pin a) (tree raw pin b)

variable {v k : Nat}

private theorem rule (raw pin z cap : Nat) (x : Bank k) (out : Nat → Words.Expr)
    (next : Bank k → Words.Expr) (r : Rule k) :
    r.eval z cap (fun i => tree raw pin (out i)) (fun s => tree raw pin (next s)) x =
      tree raw pin (r.eval z cap out next x) := by
  induction r with
  | lit | out | again => rfl
  | not _ ih => rw [Rule.eval, Rule.eval, ih, tree]
  | and _ _ ih ig | or _ _ ih ig | xor _ _ ih ig => rw [Rule.eval, Rule.eval, ih, ig, tree]
  | iteLt _ _ _ _ ih ig => rw [Rule.eval, Rule.eval, ih, ig]; split <;> rfl

private theorem run (raw pin z cap : Nat) (out : Nat → Words.Expr) (r : Rule k) (t : Nat) :
    r.run z cap (fun i => tree raw pin (out i)) t = fun s => tree raw pin (r.run z cap out t s) := by
  induction t with
  | zero => rfl
  | succ t ih => funext s; rw [Rule.run, ih, rule, Rule.run]

def term {v : Nat} (raw pin : Expr v) : Term v → Term v
  | .lit c => .lit c
  | .var j => .var (.iteLt j raw j pin)
  | .not a => .not (term raw pin a)
  | .and a b => .and (term raw pin a) (term raw pin b)
  | .or a b => .or (term raw pin a) (term raw pin b)
  | .xor a b => .xor (term raw pin a) (term raw pin b)
  | .iteLt i j a b => .iteLt i j (term raw pin a) (term raw pin b)
  | .iter t cap init r body => .iter t cap init r (term raw.wk pin.wk body)

theorem eval_term (raw pin : Expr v) (e : Term v) (z : Nat) (x : Bank v) :
    (term raw pin e).eval z x = tree (raw.eval z x) (pin.eval z x) (e.eval z x) := by
  induction e with
  | lit | var => rfl
  | not _ ih => rw [term, Term.eval, Term.eval, ih, tree]
  | and _ _ ih ig | or _ _ ih ig | xor _ _ ih ig => rw [term, Term.eval, Term.eval, ih, ig, tree]
  | iteLt _ _ _ _ ih ig => rw [term, Term.eval, Term.eval, ih, ig]; split <;> rfl
  | iter t cap init r body ih =>
    have he (i : Nat) : (term raw.wk pin.wk body).eval z (push i x) =
        tree (raw.eval z x) (pin.eval z x) (body.eval z (push i x)) := by
      rw [ih, Expr.eval_wk, Expr.eval_wk]; rfl
    rw [term, Term.eval, Term.eval, funext he, run]

open Sharing

private theorem slot_tree (raw pin : Nat) (e : Words.Expr) (h b j : Nat) :
    slot id h (clip (raw+pin+1) (tree raw pin e)) b j = slot (wire raw pin) h e b j := by
  induction e generalizing h b j with
  | lit => rw [tree, clip, slot, slot]
  | var i =>
    have lt : wire raw pin i < raw+pin+1 := by unfold wire; split <;> omega
    rw [tree, clip, ite_eq_left lt, slot, slot]; rfl
  | not _ ih => cases h <;> simp only [tree, clip, slot, nodeGate, ih]
  | and _ _ ih ig | or _ _ ih ig | xor _ _ ih ig =>
    cases h <;> simp only [tree, clip, slot, nodeGate, ih, ig]

private def direct : Layers := ⟨0, 0, 0, fun _ _ => .lit false⟩

private theorem direct_wire : direct.wire direct.inputs id = id := by
  funext j
  simp [Layers.wire, direct, root, slots]

def code (raw pin cut cells b j : E) (e : Term 1) (r : Nat) :=
  (term raw pin (PanelCursor.clipTerm cut e)).code 0 1 (raw+pin+1) cells b j r

theorem spec {z i h r : Nat} (raw pin cut cells b j : E) (e : Term 1)
    (hi : i < (z+2)^r) (hc : val z i cells = slots h) :
    (code raw pin cut cells b j e r).Spec z i (slot (wire (val z i raw) (val z i pin)) h
      (clip (val z i cut) (e.eval z (arg i))) (val z i b) (val z i j)) := by
  have hp := (term raw pin (PanelCursor.clipTerm cut e)).spec 0 1 (raw+pin+1)
    cells b j r direct hi rfl rfl hc
  rw [direct_wire, eval_term, PanelCursor.eval_clipTerm,
    show (raw+pin+1).eval z (arg i) = raw.eval z (arg i) + pin.eval z (arg i) + 1 from rfl,
    slot_tree] at hp
  exact hp

end Plug

/-- The external tables are applied to expressions at the original gate ID.
    They need no substitution law under extra bound registers. -/
def patchPlan (raw cut cells : E) (e : Term 1) (predict src : E → E) : Plan E := fun b =>
  ⟨cells, b+(cells-1), fun j => Plug.code raw (src (predict (Trail.path cells j))) cut cells b j e⟩

theorem patch_models {z i h : Nat} {raw cut cells : E} {e : Term 1} {predict src : E → E}
    {A : Sharing.Bus} {X : Words.Expr} (hc : val z i cells = Sharing.slots h)
    (he : e.eval z (arg i) = X) (ha : ∀ t, t < val z i raw → A t = t)
    (hs : Table z i (PinOK z i) src A)
    (hp : ∀ w, Along (fun t => t < val z i raw ∨ t = val z i (predict w)) (val z i w) X) :
    Models z i (PinOK z i) (patchPlan raw cut cells e predict src)
      (Sharing.patch h (clip (val z i cut) X) A) := by
  intro b
  refine ⟨hc, ?_, ?_⟩
  · change val z i b + (val z i cells - 1) = _
    rw [hc]; rfl
  intro j r hi hj
  let w := Trail.path cells j
  let pin := src (predict w)
  obtain ⟨u, a, hit, hw⟩ := Trail.locate_path (j := j) hc hj
  have seen := (hp w).clipped (val z i cut)
  rw [show val z i w = Trail.reverse (h+1) a from hw] at seen
  have eq (t : Nat) (ht : t < val z i raw ∨ t = val z i (predict w)) :
      Plug.wire (val z i raw) (val z i pin) t = A t := by
    unfold Plug.wire
    split
    · exact (ha _ ‹_›).symm
    · rw [ht.resolve_left ‹_›]; exact hs _
  have spec := Plug.spec raw pin cut cells b j e hi hc
  rw [he, Along.agree eq hit seen] at spec
  exact spec

#print axioms patch_models
end CCV.ProbeCursor
