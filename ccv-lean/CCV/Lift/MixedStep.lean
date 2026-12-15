import CCV.Lift.MixedCert

namespace CCV.Lift.Mixed

open CCV.Model

variable {N : Nat} {V : Type} (A : Ops N V)

def Ops.product : List V → V
  | [] => A.I
  | x :: xs => A.scale x (Ops.product xs)

def Ops.elem : Nat → List V → V
  | 0, _ => A.I
  | _ + 1, [] => A.num 0
  | k + 1, x :: xs => A.add (Ops.elem (k + 1) xs) (A.scale x (Ops.elem k xs))

/-- Bounding every proper nonempty sublist product also bounds a largest one;
the sublist selects positions, so repeated entries cause no ambiguity. -/
structure Products (xs ys : List V) : Prop where
  total : A.product ys = A.product xs
  part : ∀ us : List V, us.Sublist ys → 0 < us.length → us.length < xs.length →
    A.le (A.product us) (A.elem us.length xs)

inductive Paired : List V → List V → Prop where
  | nil : Paired [] []
  | cons {x y : V} {xs ys : List V} (lo : A.le x y) (hi : A.le y (A.add x (A.num 2)))
      (tail : Paired xs ys) : Paired (x :: xs) (y :: ys)

def Small (xs : List V) := ∀ y ∈ xs, A.positive y ∧ A.le y (A.num 2)

inductive Origin (x : Nat → Bool) : Gate N → Val N → Prop where
  | input (i) : Origin x (.input i) (.bit (x i))
  | const (b) : Origin x (.const b) (.bit b)
  | load (u) : Origin x (.load u) (.plane u)

/-- Ordered ideal witnesses, before charging each output separately. -/
inductive Recipe : Gate N → List (Ticket N V) → List (Ticket N V) → Prop where
  | neg {c b} (p) (hc : c.tag = .bit b) : Recipe (.neg p) [c] [Ops.flip b c]
  | dual {c u} (p) (hc : c.tag = .plane u) : Recipe (.dual p) [c] [A.dual u c]
  | cmp {c d b e} (p q) (hc : c.tag = .bit b) (hd : d.tag = .bit e) :
      Recipe (.cmp p q) [c, d] [A.lower (.bit (b && e)) c d, A.upper (.bit (b || e)) c d]
  | meetJoin {c d u w} (p q) (hc : c.tag = .plane u) (hd : d.tag = .plane w) :
      Recipe (.meetJoin p q) [c, d]
        [A.lower (.plane (u.meet w)) c d, A.upper (.plane (u.join w)) c d]
  | pack {c d b e i j} (p q) (hij : i ≠ j) (hc : c.tag = .bit b) (hd : d.tag = .bit e) :
      Recipe (.pack i j p q) [c, d] [A.packed i j b e c d]
  | split {c u} (i p) (hc : c.tag = .plane u) :
      Recipe (.split i p) [c] [A.splitLeft i u c, A.splitRight i u c]

inductive Step (x : Nat → Bool) : Gate N → List (Ticket N V) → List (Ticket N V) → Prop where
  | pad : Step x .pad [] []
  | drop (p c) : Step x (.drop p) [c] []
  | copy (p c) : Step x (.copy p) [c] [c]
  | perm {c u} (f p) (ok : ((List.finRange N).map f).Nodup) (hc : c.tag = .plane u)
      (hs : (A.slots (A.relabel f u c)).Perm (A.slots c)) :
      Step x (.perm f p) [c] [A.relabel f u c]
  | source {g u} (hs : Origin x g u) (small : Small A (A.slots (A.initial u))) :
      Step x g [] [A.initial u]
  | paid {g cs ds} (r : Recipe A g cs ds) (prod : Products A (A.collect cs) (A.collect ds))
      (form : ∀ d ∈ ds, Formed A d)
      (pair : ∀ d ∈ ds, Paired A (A.slots d) (A.slots (A.charge d))) :
      Step x g cs (ds.map A.charge)

variable {A} {g : Gate N} {cs ds : List (Ticket N V)}

theorem Recipe.arity (r : Recipe A g cs ds) :
    1 ≤ (A.collect cs).length ∧ (A.collect cs).length ≤ 4 ∧
      (A.collect ds).length = (A.collect cs).length := by
  cases r <;> simp [Ops.collect, Ops.slots_length, *, Ops.flip, Ops.dual, Ops.lower,
    Ops.upper, Ops.packed, Ops.splitLeft, Ops.splitRight, Ops.bitTicket]

theorem Paired.append {xs ys us vs : List V}
    (h : Paired A xs ys) (k : Paired A us vs) : Paired A (xs ++ us) (ys ++ vs) := by
  induction h with
  | nil => exact k
  | cons lo hi _ ih => exact .cons lo hi ih

theorem Paired.length {xs ys : List V} (h : Paired A xs ys) : ys.length = xs.length := by
  induction h with
  | nil => rfl
  | cons _ _ _ ih => simp only [List.length_cons, ih]

theorem Paired.collect (h : ∀ d ∈ ds, Paired A (A.slots d) (A.slots (A.charge d))) :
    Paired A (A.collect ds) (A.collect (ds.map A.charge)) := by
  induction ds with
  | nil => exact .nil
  | cons d ds ih =>
    simp only [List.forall_mem_cons] at h
    exact h.1.append (ih h.2)

/-- Forget the tickets, retaining exactly the alternatives of the slot lemma. -/
theorem Step.effect {x} (s : Step A x g cs ds) :
    A.collect ds = [] ∨ (A.collect cs = [] ∧ Small A (A.collect ds)) ∨
    (A.collect ds).Perm (A.collect cs) ∨
    ∃ ys, 1 ≤ (A.collect cs).length ∧ (A.collect cs).length ≤ 4 ∧
      ys.length = (A.collect cs).length ∧ (∀ y ∈ ys, A.positive y) ∧
      Products A (A.collect cs) ys ∧ Paired A ys (A.collect ds) := by
  cases s with
  | pad | drop => exact .inl rfl
  | copy => exact .inr (.inr (.inl (.refl _)))
  | source _ sm => exact .inr (.inl ⟨rfl, by simpa [Ops.collect] using sm⟩)
  | perm _ _ _ _ hp => exact .inr (.inr (.inl (by simpa [Ops.collect] using hp)))
  | paid r prod form pair =>
    obtain ⟨lo, hi, eq⟩ := r.arity
    refine .inr (.inr (.inr ⟨_, lo, hi, eq, ?_, prod, Paired.collect pair⟩))
    intro y hy
    obtain ⟨d, hd, hm⟩ := List.mem_flatMap.mp hy
    exact (form d hd).positive y hm

#print axioms Recipe.arity
#print axioms Paired.collect
#print axioms Step.effect

end CCV.Lift.Mixed
