import CCV.NamedCursor.Table

namespace CCV.NamedCursor.Engine
open IndexExpr Words.CarryMap
open VM (Tracks)

abbrev Source := E → E → E → E → Wire

def ca {α : Type} [OfNat α 3] (r a b n lo d t : α) : Args α := ⟨3,r,a,b,n,lo,d,t⟩

def carryBody (L R : Source) (p : Args E) : Wire :=
  let i := p.v
  let x := L p.kind p.a p.b i
  let y := R p.kind p.a p.b i
  let child := fun off t => jump (ca p.kind p.a p.b p.u off (p.w/2) t)
  let hi := i+p.w/2
  branch p.w 2
    (branch i p.u (branch p.t 1 (fork .and x y) (fork .xor x y))
      (branch p.t 1 (lit false) (lit true)))
    (branch p.t 1 (fork .or (child hi 0) (fork .and (child hi 1) (child i 0)))
      (fork .and (child hi 1) (child i 1)))

def carryAt (d r a b n : E) (c : Wire) : Wire :=
  fork .or (jump (ca r a b n 0 d 0)) (fork .and (jump (ca r a b n 0 d 1)) c)

def addAt (d r a b i : E) (l u : Wire) : Wire :=
  fork .xor (fork .xor l u) (carryAt d r a b i (lit false))

namespace Context
variable (C : Context)

structure Sources (L R : Source) (r a b : Nat) (Xw Yw : Words.Word) : Prop where
  small : r < C.vm.cap ∧ a < C.vm.cap ∧ b < C.vm.cap
  point : ∀ (x : X) (u v w i : E), u.eval C.vm.z x = r → v.eval C.vm.z x = a →
    w.eval C.vm.z x = b → i.eval C.vm.z x < C.B →
      C.vm.Tracks x (Xw (i.eval C.vm.z x)) (L u v w i) ∧
      C.vm.Tracks x (Yw (i.eval C.vm.z x)) (R u v w i)

variable {C} {L R : Source} {r a b n : Nat} {Xw Yw : Words.Word}
  (ready : C.vm.Offers 3 (carryBody L R fields)) (src : C.Sources L R r a b Xw Yw)

include ready src in
theorem carry_tree (hn : n ≤ C.B) (h lo : Nat) (hs : lo + 2^h ≤ C.B) :
    C.vm.Calls (ca r a b n lo (2^h) 0) (tree Xw Yw n h lo).g ∧
    C.vm.Calls (ca r a b n lo (2^h) 1) (tree Xw Yw n h lo).p := by
  have bd := C.bounds
  have small := src.small
  induction h generalizing lo with
  | zero =>
    rw [tree]
    constructor <;> apply VM.enter ready rfl (by unfold Args.Small; dsimp only [ca]; omega) <;>
      intro c d j <;> unfold carryBody <;> apply Tracks.left (by exact Nat.lt_succ_self 1)
    · split
      · next h =>
        refine Tracks.left h (Tracks.left Nat.zero_lt_one ?_)
        have ht := src.point (frame (ca r a b n lo 1 0) c d j) fields.kind fields.a fields.b fields.v
          rfl rfl rfl (Nat.lt_of_lt_of_le h hn)
        exact Tracks.and ht.1 ht.2
      · next h => exact Tracks.right h (Tracks.left Nat.zero_lt_one (Tracks.lit false))
    · split
      · next h =>
        refine Tracks.left h (Tracks.right (Nat.lt_irrefl 1) ?_)
        have ht := src.point (frame (ca r a b n lo 1 1) c d j) fields.kind fields.a fields.b fields.v
          rfl rfl rfl (Nat.lt_of_lt_of_le h hn)
        exact Tracks.xor ht.1 ht.2
      · next h => exact Tracks.right h (Tracks.right (Nat.lt_irrefl 1) (Tracks.lit true))
  | succ h ih =>
    have e : 2^(h+1)/2 = 2^h := by rw [Nat.pow_succ]; omega
    have big : ¬ 2^(h+1) < 2 := by rw [Nat.pow_succ]; have := Nat.two_pow_pos h; omega
    have left := ih lo (by rw [Nat.pow_succ] at hs; omega)
    have right := ih (lo+2^h) (by rw [Nat.pow_succ] at hs; omega)
    have gl := left.1
    have pl := left.2
    have gh := right.1
    have ph := right.2
    rw [← e] at gl pl gh ph
    rw [tree]
    constructor <;> apply VM.enter ready rfl (by unfold Args.Small; dsimp only [ca]; omega) <;>
      intro c d j <;> unfold carryBody <;> refine Tracks.right big ?_
    · refine Tracks.left Nat.zero_lt_one ?_
      change C.vm.Tracks _ (.or (tree Xw Yw n h (lo+2^h)).g
        (.and (tree Xw Yw n h (lo+2^h)).p (tree Xw Yw n h lo).g)) _
      rw [← e]
      exact Tracks.or (Tracks.jump gh) (Tracks.and (Tracks.jump ph) (Tracks.jump gl))
    · refine Tracks.right (Nat.lt_irrefl 1) ?_
      change C.vm.Tracks _ (.and (tree Xw Yw n h (lo+2^h)).p (tree Xw Yw n h lo).p) _
      rw [← e]
      exact Tracks.and (Tracks.jump ph) (Tracks.jump pl)

variable {x : X} {d u v w i : E} {c : Wire} {e : Words.Expr}

include ready src in
theorem carry_at (hd : d.eval C.vm.z x = C.B) (hu : u.eval C.vm.z x = r)
    (hv : v.eval C.vm.z x = a) (hw : w.eval C.vm.z x = b)
    (hi : i.eval C.vm.z x ≤ C.B) (hc : C.vm.Tracks x e c) :
    C.vm.Tracks x (Words.carry C.k (i.eval C.vm.z x) Xw Yw e) (carryAt d u v w i c) := by
  obtain ⟨hg,hp⟩ := carry_tree ready src hi C.k 0 (by rw [Nat.zero_add]; exact Nat.le_refl _)
  unfold carryAt Words.carry Words.CarryMap.feed
  refine Tracks.or (Tracks.jump ?_) (Tracks.and (Tracks.jump ?_) hc) <;>
    simp only [ca, eval, hd, hu, hv, hw]
  · exact hg
  · exact hp

include ready src in
theorem add_at (hd : d.eval C.vm.z x = C.B) (hu : u.eval C.vm.z x = r)
    (hv : v.eval C.vm.z x = a) (hw : w.eval C.vm.z x = b)
    (hi : i.eval C.vm.z x < C.B) :
    C.vm.Tracks x (Words.add C.k Xw Yw (i.eval C.vm.z x)) (addAt d u v w i (L u v w i) (R u v w i)) := by
  obtain ⟨hl,hr⟩ := src.point x u v w i hu hv hw hi
  exact Tracks.xor (Tracks.xor hl hr)
    (carry_at ready src hd hu hv hw (Nat.le_of_lt hi) (Tracks.lit false))

#print axioms carry_tree
#print axioms add_at

end Context
end CCV.NamedCursor.Engine
