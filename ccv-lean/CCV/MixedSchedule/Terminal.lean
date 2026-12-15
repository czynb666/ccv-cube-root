import CCV.MixedSchedule.Driver
import CCV.MixedSchedule.Route
import CCV.MixedSchedule.ReadoutInt

namespace CCV.MixedSchedule

open Encoding.Extra.Mixed Model Spin
open MixedInput (ok records output assembled readKind accepted)
open Lift.Mixed (net)

variable {m P a p i : Nat} (hn : 3 ≤ a+1) {b : Data m P (a+1)}
    {t : Tick P (a+1)} {s : Store (Val (a+1))}

def lastCell (t : Tick P (a+1)) (b : Data m P (a+1)) (p : Nat) : Cell P (a+1) :=
  Route.cell b (frame hn t b (stages P)) p

def terminal (t : Tick P (a+1)) (b : Data m P (a+1)) (p : Nat) : Option (Val (a+1)) :=
  (readKind P (output b) p).map fun k => readout k (lastCell hn t b p)

theorem terminal_empty (t : Tick 0 (a+1)) (b : Data m 0 (a+1)) :
    terminal hn t b = fun _ => none := by
  funext p
  simp [terminal, readKind]

theorem lastCell_eq (t : Tick P (a+1)) (ha : ok b = true) (hp : p < 2*P)
    (hi : i < 17*P) (he : (net b.input (List.ofFn (records b))).ports.out p = some i) :
    loadCell (lastCell hn t b p) = old hn t b (stages P) i := by
  have hpad : i < pad P := Nat.lt_of_lt_of_le hi (Nat.le_max_right _ _)
  rw [lastCell, Route.cell_eq ha hp hi he, old, load, receive, dite_eq_left hpad]

theorem terminal_eq (ht : CorrectTick hn t) (ha : ok b = true)
    (hs : run b.input (List.ofFn (records b)) = some s) : terminal hn t b = s.out := by
  obtain ⟨hr,_,hw⟩ := accepted ha
  have kinds := MixedInput.readKind_eq hr hw
  rw [← iterate_readout hn List.length_ofFn hs]
  funext p
  rw [terminal, kinds, Lift.Mixed.observe]
  cases hk : (kindsOf (List.ofFn (records b))).out p with
  | none => rfl
  | some k =>
    have hp : p < 2*P := by
      by_cases h : p < 2*P
      · exact h
      rw [← kinds, readKind, ite_eq_right h] at hk
      contradiction
    obtain ⟨hape,hbound⟩ := MixedInput.port_info hs p
    rw [← Option.isSome_map (f := Val.kind), ← Lift.Mixed.static_kinds hs, hk] at hape
    obtain ⟨i,he⟩ := Option.isSome_iff_exists.mp hape
    have hi := hbound i he
    have hi' : i < (assembled b).length := by rw [MixedInput.assembled_eq hr hw]; exact hi
    have lim := Lift.Mixed.row_bound b.input (List.ofFn (records b))
    rw [List.length_ofFn] at lim
    have eq := lastCell_eq hn t ha hp (Nat.lt_of_lt_of_le hi lim) he
    have pd : (Congruence.tensorRep hn).PD (Coordinates.decode (loadCell (lastCell hn t b p))) := by
      rw [eq]
      exact (old_precise hn ht ha (Nat.le_refl _) hi').1
    simp [he, Slots.Mix.observed, hi, readout_eq hn k _ pd, eq, old_eq hn ht ha (Nat.le_refl _),
      MixedInput.assembled_eq hr hw, trajectory]

def interpretWith (t : Tick P (a+1)) (b : Data m P (a+1)) : Option (Nat → Option (Val (a+1))) :=
  if ok b then
    if P = 0 then some (fun _ => none) else some (terminal hn t b)
  else none

theorem interpretWith_eq (ht : CorrectTick hn t) (b : Data m P (a+1)) :
    interpretWith hn t b = (execute b).map Store.out := by
  cases ha : ok b with
  | false => rw [interpretWith, ha, (MixedInput.flag_reject b).mp ha]; rfl
  | true =>
    obtain ⟨s,hs⟩ := accepted_run ha
    have hex : execute b = some s := execute_iff.mpr ⟨records b,(accepted ha).1,hn,hs⟩
    rw [interpretWith, ite_eq_left ha, hex, Option.map_some, ← terminal_eq hn ht ha hs]
    split
    next h => subst P; rw [terminal_empty]
    next => rfl

theorem interpretWith_encode (ht : CorrectTick hn t) (x : Fin m → Bool)
    {ds : Rows P (a+1)} (hc : Covered m ds) :
    interpretWith hn t (encode x ds hc) =
      (run (Encoding.Extra.extend x) (List.ofFn ds)).map Store.out := by
  rw [interpretWith_eq hn ht, execute_encode x hc hn]

#print axioms lastCell_eq
#print axioms terminal_eq
#print axioms interpretWith_eq
#print axioms interpretWith_encode

end CCV.MixedSchedule
