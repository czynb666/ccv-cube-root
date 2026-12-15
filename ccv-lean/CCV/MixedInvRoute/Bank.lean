import CCV.MixedInvRoute.Dense
import CCV.MixedInvRoute.Budget
import CCV.MixedSchedule.Outputs

namespace CCV.MixedInvRoute
open Sharing MixedSchedule MixedSeries
open MixedInput (assembled inputs ok)
open MixedBridge (realTape precision)
open MixedCoefficients (fzero)
open MixedClear (Inputs Port)
open Encoding.Extra.Mixed (Data)
open Replay (sizeBits)

private def constant {α : Type} (z : α) : System α :=
  ⟨fun _ => z, fun _ _ => z, fun _ _ _ => z⟩

/-- All inverse coefficients needed for one tick. Gates are independent of
    the stage number; successive stages differ only in the tape they read. -/
def invB (m P k : Nat) (raw : Bus) (panel : RowLayout.Grid) (src : Bus) : Build (System Port) :=
  if P = 0 then seqB emptyB fun z => pureB (constant z)
  else denseB (variables P (k+1)) (routeN m P k) (flatB m P k raw panel src)

def invN (m P k : Nat) := if P = 0 then 2 else denseN (variables P (k+1)) (routeN m P k)
def invD (m P k : Nat) := routeD m P k

def invPorts (m P k s : Nat) : System Port :=
  if P = 0 then constant (emptyOut s)
  else denseOut (variables P (k+1)) (routeN m P k) s (routeOut m P k)

@[simp] theorem inv_size (m P k : Nat) (raw : Bus) (panel : RowLayout.Grid) (src : Bus) (s : Nat) :
    (invB m P k raw panel src s).size = invN m P k := by
  rw [invB, invN]
  split <;> rfl

theorem inv_out (m P k : Nat) (raw : Bus) (panel : RowLayout.Grid) (src : Bus) (s : Nat) :
    (invB m P k raw panel src s).out = invPorts m P k s := by
  rw [invB, invPorts]
  split
  · rfl
  · exact dense_out (flat_out m P k raw panel src)

variable {m P k j s d : Nat} {v : Trace} {b : Data m P (k+1)} {raw src : Bus} {panel : RowLayout.Grid}

theorem inv_spec_if (hn : 3 ≤ k+1) (ha : ok b = true) (hj : j ≤ stages P)
    (hr : Rep v b.env s d (inputs m P (k+1)) raw Words.Expr.var)
    (hp : Route.PanelWires v b.env s d b panel)
    (hf : 0 < P → Route.TapeWires v b.env s d (realTape hn b j) src) :
    Spec v s (invB m P k raw panel src) (invN m P k) (fun out =>
      Inputs v b.env (s+invN m P k) (d+invD m P k) (variables P (k+1)) (precision P k)
        out (invSystem P k j (assembled b) (realTape hn b j))) := by
  rw [invB, invN]
  split
  next h =>
    subst P
    have he : invSystem 0 k j (assembled b) (realTape hn b j) = constant fzero := by
      simp [invSystem, assembled, isInv, constant]
    rw [he]
    refine Spec.seq (m := 0) (empty_spec (ρ := b.env) (d := d) (B := precision 0 k)) ?_
    intro z hz
    exact Spec.pure ⟨fun _ _ => hz, fun _ _ _ _ => hz, fun _ _ _ _ _ _ => hz⟩
  next hP =>
    refine dense_spec invSystem_u ?_
    intro p _ q a h
    exact flat_spec hn ha hj (hr.mono h (Nat.le_refl _)) (hp.mono h (Nat.le_refl _))
      ((hf (Nat.pos_of_ne_zero hP)).mono h (Nat.le_refl _)) p q

theorem inv_spec (hn : 3 ≤ k+1) (ha : ok b = true) (hj : j ≤ stages P)
    (hr : Rep v b.env s d (inputs m P (k+1)) raw Words.Expr.var)
    (hp : Route.PanelWires v b.env s d b panel)
    (hf : Route.TapeWires v b.env s d (realTape hn b j) src) :
    Spec v s (invB m P k raw panel src) (invN m P k) (fun out =>
      Inputs v b.env (s+invN m P k) (d+invD m P k) (variables P (k+1)) (precision P k)
        out (invSystem P k j (assembled b) (realTape hn b j))) :=
  inv_spec_if hn ha hj hr hp (fun _ => hf)

private theorem dense_mono {n N r R : Nat} (hn : n ≤ r) (hN : N ≤ R) :
    denseN n N ≤ denseN r R :=
  Nat.add_le_add_left (Nat.mul_le_mul hn (Nat.mul_le_mul hn (Nat.mul_le_mul (Nat.succ_le_succ hn) hN))) 2

/-- The whole inverse bank pays one lane per linear or ordered quadratic
    entry. None of the lanes reads another lane's outputs. -/
theorem inv_budget : ∃ e c, ∀ m P k,
    let L := inputs m P (k+1)
    invN m P k ≤ (L+2)^e ∧ invD m P k ≤ c * sizeBits L ^ 4 := by
  obtain ⟨a,c,h⟩ := route_budget
  have poly (b : Nat) : Poly (fun l => (l+2)^b) := ⟨b,fun _ => Nat.le_refl _⟩
  obtain ⟨e,he⟩ := denseN_poly (poly 24) (poly a)
  refine ⟨e,c,?_⟩
  intro m P k L
  obtain ⟨hn,hd⟩ := h m P k
  refine ⟨Nat.le_trans ?_ (he L),hd⟩
  rw [invN]
  split
  · exact Nat.le_add_right ..
  next hz =>
    have hv := (Bounds.nonempty m (k+1) (Nat.pos_of_ne_zero hz)).2.2.vars.poly
    exact dense_mono (Nat.le_trans (Nat.le_add_right _ 2) hv) hn

#print axioms inv_size
#print axioms inv_out
#print axioms inv_spec
#print axioms inv_budget

end CCV.MixedInvRoute
