import CCV.BuildCursor.Core

namespace CCV.BuildCursor
open Sharing IndexExpr

variable {z i : Nat} {α β A B : Type} {R : α → A → Prop} {S : β → B → Prop}

def skip (x : α) : Plan α := fun _ => ⟨0, x, fun _ => flat (.lit false)⟩

theorem skip_models {x : α} {X : A} (h : R x X) : Models z i R (skip x) (pureB X) :=
  fun _ => ⟨rfl, h, fun _ _ _ hj => False.elim (Nat.not_lt_zero _ hj)⟩

def Block.append (a : Block α) (d : Block β) : Block β where
  size := a.size + d.size
  out := d.out
  emit j r := dispatch j a.size (a.emit j r) (d.emit (j-a.size) r)

theorem Correct.append {a : Block α} {d : Block β} {p : Build A} {q : A → Build B} {b : Nat}
    (ha : Correct z i R a (p b)) (hd : Correct z i S d (q (p b).out (b+(p b).size))) :
    Correct z i S (a.append d) (seqB p q b) := by
  refine ⟨?_, hd.out, ?_⟩
  · change val z i a.size + val z i d.size = (p b).size + (q (p b).out (b+(p b).size)).size
    rw [ha.size, hd.size]
  intro j r hi hj
  change val z i j < (p b).size + (q (p b).out (b+(p b).size)).size at hj
  change (dispatch j a.size _ _).Spec z i
    (if val z i j < (p b).size then (p b).gate (val z i j) else
      (q (p b).out (b+(p b).size)).gate (val z i j - (p b).size))
  apply dispatch_spec
  · intro h
    rw [ha.size] at h
    rw [ite_eq_left h]
    exact ha.gate j r hi h
  · intro h
    rw [ha.size] at h
    rw [ite_eq_right (Nat.not_lt.mpr h)]
    have he : val z i (j-a.size) = val z i j - (p b).size :=
      congrArg (val z i j - ·) ha.size
    rw [← he]
    exact hd.gate _ r hi (by omega)

/-- `next` is constructed once, using symbolic output addresses of `a`. -/
def chain (a : Plan α) (next : α → Plan β) : Plan β := fun b =>
  let c := a b
  c.append (next c.out (b+c.size))

theorem Models.chain {a : Plan α} {p : Build A} {next : α → Plan β} {q : A → Build B}
    (ha : Models z i R a p) (hn : ∀ x X, R x X → Models z i S (next x) (q X)) :
    Models z i S (chain a next) (seqB p q) := by
  intro b
  apply (ha b).append
  have he : val z i (b+(a b).size) = val z i b + (p (val z i b)).size :=
    congrArg (val z i b + ·) (ha b).size
  rw [← he]
  exact hn _ _ (ha b).out _

/-- An arbitrary number of cells uses a single copy of the emitter. -/
def tabulate (k n : E) (a : E → Plan α) : Plan (E → α) := fun b =>
  let row := fun t => a t (b+t*n)
  ⟨k*n, fun t => (row t).out, fun j => (row (j/n)).emit (j%n)⟩

theorem tabulate_models {k n : E} {a : E → Plan α} {p : Nat → Build A}
    (each : ∀ t, Models z i R (a t) (p (val z i t)))
    (stride : ∀ t, t < val z i k → ∀ b, (p t b).size = val z i n) :
    Models z i (Table z i R) (tabulate k n a) (parB (val z i k) (val z i n) p) := by
  intro b
  refine ⟨rfl, fun t => (each t (b+t*n)).out, ?_⟩
  intro j r hi hj
  obtain ⟨ht, hm, _, _⟩ := parB_decode (k := val z i k) (n := val z i n)
    (val z i b) p (j := val z i j) hj
  refine (each (j/n) (b+(j/n)*n)).gate (j%n) r hi ?_
  rw [stride (val z i (j/n)) ht]
  exact hm

def Both (R : α → A → Prop) (S : β → B → Prop) (x : α × β) (X : A × B) : Prop :=
  R x.1 X.1 ∧ S x.2 X.2

def together (a : Plan α) (d : Plan β) := chain a fun x => chain d fun y => skip (x,y)

theorem Models.together {a : Plan α} {p : Build A} {d : Plan β} {q : Build B}
    (ha : Models z i R a p) (hd : Models z i S d q) :
    Models z i (Both R S) (together a d) (seqB p fun x => seqB q fun y => pureB (x,y)) :=
  ha.chain fun _ _ hx => hd.chain fun _ _ hy => skip_models ⟨hx, hy⟩

#print axioms Correct.append
#print axioms Models.chain
#print axioms tabulate_models
#print axioms Models.together

end CCV.BuildCursor
