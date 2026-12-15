import CCV.Lift.PlaneSlots

namespace CCV.Lift.Mixed

variable {N : Nat} {V : Type} (A : Ops N V)

def copies (b : V) : Nat → V
  | 0 => A.num 0
  | k + 1 => A.add (copies b k) b

/-- An elementary bound for an arbitrary number of records, using only the
first elementary symmetric sum. It grows exponentially, not at cube-root scale. -/
def coarse : Nat → V
  | 0 => A.num 2
  | k + 1 => A.add (copies A (coarse k) 4) (A.num 2)

variable {A} {R : V}

private theorem copies_mono (h : OrderLaws A R) {b : V} (hb : A.le (A.num 0) b)
    {m n : Nat} (mn : m ≤ n) : A.le (copies A b m) (copies A b n) := by
  induction mn with
  | refl => exact h.refl _
  | step _ ih => exact h.trans ih (h.grow hb)

private theorem elem_le (h : OrderLaws A R) {xs : List V} {b : V}
    (old : ∀ x ∈ xs, A.positive x ∧ A.le x b) :
    A.le (A.elem 1 xs) (copies A b xs.length) := by
  induction xs with
  | nil => exact h.refl _
  | cons x xs ih =>
    obtain ⟨hx, hxb⟩ := old x (.head _)
    have tail := ih (fun y hy => old y (.tail _ hy))
    have z : A.elem 0 xs = A.I := by rw [Ops.elem]
    rw [Ops.elem, z, hx.1]
    exact h.add_mono tail hxb

private theorem first_product (h : OrderLaws A R) (zero : ∀ x, A.add (A.num 0) x = x)
    {xs ys : List V} (prod : Products A xs ys) (eq : ys.length = xs.length)
    {y : V} (mem : y ∈ ys) (pos : A.positive y) : A.le y (A.elem 1 xs) := by
  by_cases many : 1 < xs.length
  · have e := prod.part [y] (List.singleton_sublist.mpr mem) (Nat.lt_succ_self 0) many
    change A.le (A.scale y A.I) (A.elem 1 xs) at e
    rwa [pos.1] at e
  have hy : 0 < ys.length := List.length_pos_of_mem mem
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp (show xs.length = 1 by omega)
  obtain ⟨z, rfl⟩ := List.length_eq_one_iff.mp eq
  have := List.mem_singleton.mp mem
  subst z
  have e : A.scale y A.I = A.scale x A.I := prod.total
  change A.le y (A.add (A.num 0) (A.scale x A.I))
  rw [zero, ← e, pos.1]
  exact h.refl _

theorem Paired.bound (h : OrderLaws A R) {ys zs : List V} {b : V}
    (pr : Paired A ys zs) (hi : ∀ y ∈ ys, A.le y b) :
    ∀ z ∈ zs, A.le z (A.add b (A.num 2)) := by
  induction pr with
  | nil => simp
  | cons _ top _ ih =>
    simp only [List.forall_mem_cons] at hi ⊢
    exact ⟨h.trans top (h.add_mono hi.1 (h.refl _)), ih hi.2⟩

theorem coarse_peak (h : OrderLaws A R) (zero : ∀ x, A.add (A.num 0) x = x)
    (two : A.le (A.num 0) (A.num 2)) (n : Nat) :
    Peak (SlotStep A) n (fun a => A.le a (coarse A n)) := by
  have step {b : V} (hb : A.le (A.num 0) b) : A.le b (A.add (copies A b 4) (A.num 2)) := by
    have e := copies_mono h hb (show 1 ≤ 4 by decide)
    change A.le (A.add (A.num 0) b) (copies A b 4) at e
    rw [zero] at e
    exact h.trans e (h.grow two)
  have nonneg (k : Nat) : A.le (A.num 0) (coarse A k) := by
    induction k with
    | zero => exact two
    | succ _ ih => exact h.trans ih (step ih)
  have mono {i j : Nat} (ij : i ≤ j) : A.le (coarse A i) (coarse A j) := by
    induction ij with
    | refl => exact h.refl _
    | step _ ih => exact h.trans ih (step (nonneg _))
  intro fees now past ev hn a ha
  apply h.trans _ (mono hn)
  suffices ∀ x ∈ now ++ past, A.positive x ∧ A.le x (coarse A (fees.countP id)) from
    (this a (List.mem_append_right _ ha)).2
  refine Move.invariant ev (fun k x => A.positive x ∧ A.le x (coarse A k))
    (fun ij hx => ⟨hx.1, h.trans hx.2 (mono ij)⟩) (fun h => h) ?_
  rintro k xs zs ⟨ys, _, hi, eq, pos, prod, pair, actual⟩ old z hz
  refine ⟨actual z hz, pair.bound h ?_ z hz⟩
  intro y hy
  exact h.trans (first_product h zero prod eq hy (pos y hy))
    (h.trans (elem_le h old) (copies_mono h (nonneg k) hi))

#print axioms Paired.bound
#print axioms coarse_peak

end CCV.Lift.Mixed
