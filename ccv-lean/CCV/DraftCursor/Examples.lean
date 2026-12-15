import CCV.DraftCursor.Main

namespace CCV.DraftCursor.Examples
open Picks

private def alice : Ranking 3 := ⟨[2,0,1], by decide, by decide, rfl⟩
private def bob : Ranking 3 := ⟨[2,1,0], by decide, by decide, rfl⟩
private def table (i : Fin 2) := if i.val = 0 then alice else bob
private def pick (t : Fin 3) : Fin 3 := ⟨2-t.val, by omega⟩

private def bits := [false,true,false, false,false,false, true,false,false,
                     false,true,false, true,false,false, false,false,false]

private theorem bits_eq : encode table = bits := by decide

#guard (program (turns (by decide) table)).countP Model.BGate.isCmp == 9
#guard recordBits 3 == 261

private theorem order_ok : Draft (turns (by decide) table) pick := by
  intro t
  constructor
  · rintro ⟨u,hu,he⟩
    have hv : 2-u.val = 2-t.val := congrArg Fin.val he
    omega
  · rcases show t = 0 ∨ t = 1 ∨ t = 2 by omega with rfl|rfl|rfl
    · exact ⟨[], [0,1], rfl, by simp⟩
    · refine ⟨[2], [0], rfl, ?_⟩
      intro a ha
      rw [List.mem_singleton.mp ha]
      exact ⟨0, by decide, rfl⟩
    · refine ⟨[2], [1], rfl, ?_⟩
      intro a ha
      rw [List.mem_singleton.mp ha]
      exact ⟨0, by decide, rfl⟩

/-- The agents agree on the first good. The first agent takes good zero
    on the sole turn of the final round. All six physical outputs are fixed. -/
theorem partial_round (i : Fin 2) (g : Fin 3) :
    (net 3 2).eval bits (pin 3 2 (i.val*3+g.val)) = true ↔ i.val = (2-g.val)%2 := by
  have h : Represents table bits := bits_eq ▸ represents_encode table
  refine ((prescribed (by decide) h order_ok).2 i g).trans ?_
  constructor
  · rintro ⟨t,ht,he⟩
    have hv : 2-t.val = g.val := congrArg Fin.val he
    omega
  · intro he
    refine ⟨⟨2-g.val, by omega⟩, he.symm, Fin.ext ?_⟩
    change 2-(2-g.val) = g.val
    omega

#print axioms partial_round

end CCV.DraftCursor.Examples
