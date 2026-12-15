import CCV.BuildCursor.Arith
import CCV.Generator.Relocate
import CCV.StageCursor.Operators

namespace CCV.AluCursor
open BuildCursor
open Sharing (Bus arithSrc rhsPorts slot slots slots_step root patch nodeGate uleB)
open Generator.Template (rename)

private theorem slot_rename (src : Bus) (h : Nat) (e : Words.Expr) :
    slot src h e = slot id h (rename src e) := by
  induction h generalizing e with
  | zero => cases e <;> rfl
  | succ h ih =>
    funext b
    cases e <;> simp only [slot, rename, ih, id_eq]

private theorem rename_ule {s t : Bus} {w : Nat} {x y u v : Words.Word}
    (hx : ∀ j, j < w → rename s (x j) = rename t (u j))
    (hy : ∀ j, j < w → rename s (y j) = rename t (v j)) (H : Nat) :
    rename s (Words.ule H w x y) = rename t (Words.ule H w u v) := by
  let a := Words.CarryMap.tree y (Words.invWord x) w
  let c := Words.CarryMap.tree v (Words.invWord u) w
  have tree (k j : Nat) : rename s (a k j).g = rename t (c k j).g ∧
      rename s (a k j).p = rename t (c k j).p := by
    induction k generalizing j with
    | zero =>
      by_cases hj : j < w
      · simp only [a, c, Words.CarryMap.tree, ite_eq_left hj, Words.CarryMap.bit,
          Words.invWord, rename, hx j hj, hy j hj, and_self]
      · simp only [a, c, Words.CarryMap.tree, ite_eq_right hj, Words.CarryMap.neutral,
          rename, and_self]
    | succ k ih =>
      obtain ⟨gl, pl⟩ := ih j
      obtain ⟨gh, ph⟩ := ih (j+2^k)
      simp only [a, c, Words.CarryMap.tree, Words.CarryMap.join, rename, gl, pl, gh, ph, and_self]
  obtain ⟨g, p⟩ := tree H 0
  dsimp only [a, c] at g p
  simp only [Words.ule, Words.carry, Words.CarryMap.feed, rename, g, p]

/-- Swapping the two wire arguments preserves the entire child patch, not
    just its Boolean value. Only indices below `w` occur in the template. -/
private theorem swapped (H w : Nat) (X Y : Bus) :
    patch (2*H+4) (Words.ule H w (rhsPorts w) .var) (arithSrc w X Y 0) = uleB H w Y X := by
  have eq : rename (arithSrc w X Y 0) (Words.ule H w (rhsPorts w) .var) =
      rename (arithSrc w Y X 0) (Words.ule H w .var (rhsPorts w)) := by
    apply rename_ule <;> intro j hj <;>
      simp only [rhsPorts, rename, arithSrc, ite_eq_left hj, ite_eq_right (by omega : ¬ w+j < w),
        ite_eq_left (by omega : w+j < w+w), Nat.add_sub_cancel_left]
  unfold uleB patch
  rw [slot_rename (arithSrc w X Y 0), slot_rename (arithSrc w Y X 0), eq]

/-- NOT allocates two full copies. The selector relocates one child emitter
    to the requested copy and leaves the final NAND at the common root. -/
private def notTree (p : Plan E) : Plan E := fun b =>
  let s := (p b).size
  ⟨s+s+1, b+(s+s), fun j r =>
    let d : E := .iteLt j s 0 s
    dispatch j (s+s) ((p (b+d)).emit (j-d) r)
      (flat (.bin .nand (p b).out (p (b+s)).out) r)⟩

private theorem notTree_models {z i h : Nat} {p : Plan E} {e : Words.Expr} {src : Bus}
    (hp : Models z i (PinOK z i) p (patch h e src)) :
    Models z i (PinOK z i) (notTree p) (patch (h+1) (.not e) src) := by
  intro b
  let s := (p b).size
  have hs : val z i s = slots h := (hp b).size
  refine ⟨?_, ?_, ?_⟩
  · change val z i s + val z i s + 1 = slots (h+1)
    rw [hs, slots_step]
  · change val z i b + (val z i s + val z i s) = root (val z i b) (h+1)
    rw [hs, root, slots_step, Nat.add_sub_cancel]
  intro j r hi _
  let d : E := .iteLt j s 0 s
  change (dispatch j (s+s) _ _).Spec z i (nodeGate h (val z i b) .nand
    (slot src h e (val z i b)) (slot src h e (val z i b + slots h)) (val z i j))
  apply dispatch_spec
  · intro hj
    change val z i j < val z i s + val z i s at hj
    rw [hs] at hj
    have hd : val z i d = if val z i j < slots h then 0 else slots h := by
      change (if val z i j < val z i s then 0 else val z i s) = _
      rw [hs]
    have localLt : val z i j - val z i d < slots h := by rw [hd]; split <;> omega
    have hg := (hp (b+d)).gate (j-d) r hi localLt
    change MuxCursor.Code.Spec _ z i
      (slot src h e (val z i b + val z i d) (val z i j - val z i d)) at hg
    rw [hd] at hg
    rw [nodeGate, ite_eq_left hj]
    split
    · rw [ite_eq_left ‹_›] at hg; exact hg
    · rw [ite_eq_right ‹_›] at hg; exact hg
  · intro hj
    change val z i s + val z i s ≤ val z i j at hj
    rw [hs] at hj
    have hl : val z i (p b).out = root (val z i b) h := (hp b).out
    have hr : val z i (p (b+s)).out = root (val z i b + val z i s) h := (hp (b+s)).out
    rw [hs] at hr
    rw [nodeGate, ite_eq_right (by omega), ite_eq_right (by omega), ← hl, ← hr]
    exact flat_spec (.bin .nand (p b).out (p (b+s)).out) hi

def ult : StageCursor.Binary E := fun P w x y => notTree (ule P w y x)

theorem ult_models : StageCursor.BinSpec PinOK ult Sharing.ultB := by
  intro z i H P w x X y Y hp hx hy
  apply notTree_models
  rw [swapped]
  exact ule_models w hp hy hx

theorem ule_spec : StageCursor.BinSpec PinOK BuildCursor.ule Sharing.uleB :=
  fun {_ _ _ _} w {_ _ _ _} hp hx hy => BuildCursor.ule_models w hp hx hy

#print axioms ule_spec
#print axioms swapped
#print axioms notTree_models
#print axioms ult_models

end CCV.AluCursor
