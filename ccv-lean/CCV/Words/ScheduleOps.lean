import CCV.Words.Schedule
import CCV.Words.Gates

namespace CCV.Words.Schedule

variable {r : Bank} {c : Expr} {w n h H L J : Nat} {x y : Word}

def Both (m : CarryMap) (r : Bank) : Prop := Has m.g r ∧ Has m.p r

theorem tree (hx : Ready w x r) (hy : Ready w y r) (h start : Nat) :
    Build r (slots h 2 3) (Both (CarryMap.tree x y w h start)) := by
  induction h generalizing start r with
  | zero =>
    rw [CarryMap.tree, slots_zero]
    split
    next hs =>
      refine (band (hx _ hs) (hy _ hs)).bind (m := 1) fun _ h₁ hg => ?_
      exact (bxor ((hx _ hs).keep h₁) ((hy _ hs).keep h₁)).map
        fun _ h₂ hp => ⟨hg.keep h₂,hp⟩
    next => exact Build.done ⟨True.intro,True.intro⟩
  | succ h ih =>
    rw [CarryMap.tree, slots_succ]
    refine (ih hx hy start).bind fun _ h₁ lo => ?_
    refine (ih (hx.keep h₁) (hy.keep h₁) (start + 2^h)).bind fun _ h₂ hi => ?_
    refine (band hi.2 (lo.1.keep h₂)).bind (m := 2) fun _ h₃ htmp => ?_
    refine (bor (hi.1.keep h₃) htmp).bind (m := 1) fun _ h₄ hg => ?_
    have h34 := h₃.trans h₄
    exact (band (hi.2.keep h34) (lo.2.keep (h₂.trans h34))).map
      fun _ h₅ hp => ⟨hg.keep h₅, hp⟩

def carrySize (H : Nat) := slots H 2 3 + 2
def addSize (H w : Nat) := w * (carrySize H + 2)

theorem makeCarry (H : Nat) (hx : Ready w x r) (hy : Ready w y r) (hc : Has c r) :
    Build r (carrySize H) (Has (carry H w x y c)) := by
  refine (tree hx hy H 0).bind (m := 2) fun _ h₁ hm => ?_
  refine (band hm.2 (hc.keep h₁)).bind (m := 1) fun _ h₂ hp => ?_
  exact bor (hm.1.keep h₂) hp

theorem makeAddC (H : Nat) (hx : Ready w x r) (hy : Ready w y r) (hc : Has c r) :
    Build r (addSize H w) (Ready w (addC H x y c)) := by
  refine each fun _ hs i hi => ?_
  have hxi := hx.keep hs
  have hyi := hy.keep hs
  have hie := Nat.le_of_lt hi
  refine (makeCarry H (hxi.take hie) (hyi.take hie) (hc.keep hs)).bind (m := 2)
    fun _ h₁ hcar => ?_
  refine (bxor ((hxi i hi).keep h₁) ((hyi i hi).keep h₁)).bind (m := 1) fun _ h₂ he => ?_
  exact bxor he (hcar.keep h₂)

theorem makeAdd (H : Nat) (hx : Ready w x r) (hy : Ready w y r) :
    Build r (addSize H w) (Ready w (add H x y)) :=
  makeAddC (c := .lit false) H hx hy True.intro

theorem invert (hx : Ready w x r) : Build r w (Ready w (invWord x)) := by
  suffices Build r (w*1) (Ready w (invWord x)) by simpa using this
  exact each (fun _ h i hi => bnot ((hx i hi).keep h))

theorem makeSub (H : Nat) (hx : Ready w x r) (hy : Ready w y r) :
    Build r (w + addSize H w) (Ready w (sub H x y)) := by
  refine (invert hy).bind fun _ hs hiy => ?_
  exact makeAddC (c := .lit true) H (hx.keep hs) hiy True.intro

theorem makeLe (H : Nat) (hx : Ready w x r) (hy : Ready w y r) :
    Build r (w + carrySize H) (Has (ule H w x y)) := by
  refine (invert hx).bind fun _ hs hix => ?_
  exact makeCarry (c := .lit true) H (hy.keep hs) hix True.intro

theorem wordTree_build {join : Word → Word → Word} {empty : Word} {f : Nat → Word}
    (he : Ready w empty r)
    (hj : ∀ {s a b}, Ready w a s → Ready w b s → Build s J (Ready w (join a b)))
    (hf : ∀ s, Ext r s → ∀ i, i < n → Build s L (Ready w (f i))) :
    Build r (slots h L J) (Ready w (wordTree join empty h n f)) := by
  induction h generalizing n f r with
  | zero =>
    rw [slots_zero, wordTree]
    split
    · exact Build.done he
    · exact hf r .refl 0 (by omega)
  | succ h ih =>
    rw [wordTree, slots_succ]
    let l := min n (2^h)
    have left := ih (n := l) (f := f) he (fun s hs i hi =>
      hf s hs i (Nat.lt_of_lt_of_le hi (Nat.min_le_left _ _)))
    refine left.bind fun s hs hl => ?_
    have right := ih (n := n-l) (f := fun i => f (l+i)) (he.keep hs)
      (fun u hu i hi => hf u (hs.trans hu) _ (by omega))
    exact right.bind fun _ hu hr => hj (hl.keep hu) hr

theorem partial_row (hx : Ready w x r) (hy : Ready w y r) {i : Nat} (hi : i < w) (t : Nat) :
    Build r t (Ready t (shiftedPartial w i x y)) := by
  suffices Build r (t*1) (Ready t (shiftedPartial w i x y)) by simpa using this
  refine each fun s hs j _ => ?_
  change Build s 1 (Has (if j < i+w then (if i ≤ j then Expr.and (x (j-i)) (y i)
    else .lit false) else .lit false))
  split
  · split
    · exact band ((hx _ (by omega)).keep hs) ((hy i hi).keep hs)
    · exact Build.done True.intro
  · exact Build.done True.intro

def mulSize (H t : Nat) := slots H t (addSize H t)

theorem makeMul (H t : Nat) (hx : Ready w x r) (hy : Ready w y r) :
    Build r (mulSize H t) (Ready t (Bits.times H w x y)) := by
  unfold Bits.times mulWord sumTree mulSize
  exact wordTree_build (fun _ _ => True.intro) (makeAdd H)
    (fun _ hs _ hi => partial_row (hx.keep hs) (hy.keep hs) hi t)

#print axioms makeAdd
#print axioms makeMul

end CCV.Words.Schedule
