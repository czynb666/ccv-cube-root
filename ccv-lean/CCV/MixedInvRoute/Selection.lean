import CCV.MixedInvRoute.Address
import CCV.MixedInvRoute.Decision
import CCV.MixedInvRoute.Mask
import CCV.MixedInvRoute.Positive

namespace CCV.MixedInvRoute
open Sharing MixedClear MixedCoefficients
open MixedBridge (precision)
open MixedSchedule (pad row_capacity)
open MixedInput (assembled ok)
open Encoding.Extra.Mixed (Data)

variable {m P k j t i c : Nat} {b : Data m P (k+1)} {hn : 3 ≤ k+1} {q : Col}

def active (b : Data m P (k+1)) (i : Nat) (q : Col) :=
  hit (q.parent (pad P) k) (assembled b)[i]?

theorem active_iff : active b i q = true ↔
    (assembled b)[i]? = some (.un .inv (q.parent (pad P) k)) := hit_iff

/-- A miss includes an inverse whose parent differs from the column's row.
    Its coefficient is literally 0/1, not just a representation of zero. -/
theorem target_miss (ha : ok b = true) (h : ¬ active b i q = true) :
    target hn b j t i c q = fzero := by
  by_cases hi : isInv (assembled b)[i]? = true
  · obtain ⟨a,hr⟩ := isInv_iff.mp hi
    rw [target_inv hr]
    exact q.miss (parent_lt_pad ha hr) (fun he => h (active_iff.mpr (he ▸ hr)))
  · exact target_other (fun a he => hi (isInv_iff.mpr ⟨a,he⟩))

variable {v : Trace} {ρ : Env} {s d flag : Nat} {o : MixedKernel.Table k} {p : FMat (k+1)}

/-- Keep the table's second row index in range even for an out-of-range
    query. On every hit the reduction modulo the capacity is the identity. -/
def finishB (P t i c : Nat) (q : Col) (flag : Nat) (o : MixedKernel.Table k) : Build Port :=
  maskB (precision P k) flag (q.port (pad P) t (i % pad P) c o) o.zero

theorem finish_spec (ha : ok b = true) (hbit : Bit v ρ s d flag (.lit (active b i q)))
    (ht : MixedKernel.TableAt v ρ s d (precision P k) o p)
    (hp : active b i q = true → p = oldParent hn b j (q.parent (pad P) k)) (t c : Nat) :
    Spec v s (finishB P t i c q flag o) (maskN (precision P k)) (fun x =>
      Entry v ρ (s+maskN (precision P k)) (d+maskD) (precision P k) x (target hn b j t i c q)) := by
  have hi := Nat.mod_lt i (show 0 < pad P from Nat.le_max_left ..)
  have hrow := ht.row (Y := fun _ => p) (a := q.parent (pad P) k) hi j t c
  apply (mask_spec hbit (q.port_spec hi hrow) ht.zero).map
  intro x hx
  by_cases he : active b i q = true
  · have hr := active_iff.mp he
    have hl := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hr).1 (row_capacity ha)
    rw [ite_eq_left he, Nat.mod_eq_of_lt hl, hp he] at hx
    rw [target_inv hr]
    exact hx
  · rw [ite_eq_right he] at hx
    rw [target_miss ha he]
    exact hx

#print axioms active_iff
#print axioms target_miss
#print axioms finish_spec

end CCV.MixedInvRoute
