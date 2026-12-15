import CCV.Picks.Schedule

namespace CCV.Picks

variable {m n : Nat}

/-- Descending utility, then ascending good number. -/
def ahead (w : Fin m → Nat) (a b : Fin m) : Bool :=
  decide (w b < w a ∨ (w b = w a ∧ a.val < b.val))

private def rankLE (w : Fin m → Nat) (a b : Fin m) : Bool :=
  decide (w b < w a ∨ (w b = w a ∧ a.val ≤ b.val))

def rank (w : Fin m → Nat) : Ranking m where
  goods := (List.finRange m).mergeSort (rankLE w)
  nodup := (List.mergeSort_perm _ _).nodup_iff.mpr (List.nodup_finRange m)
  all a := (List.mergeSort_perm _ _).mem_iff.mpr (List.mem_finRange a)
  length := (List.mergeSort_perm _ _).length_eq.trans (List.length_finRange ..)

theorem rank_order (w : Fin m → Nat) :
    (rank w).goods.Pairwise (fun a b => ahead w a b = true) := by
  have ht : ∀ a b c, rankLE w a b = true → rankLE w b c = true → rankLE w a c = true := by
    simp only [rankLE, decide_eq_true_eq]
    intros
    omega
  have htot : ∀ a b, (rankLE w a b || rankLE w b a) = true := by
    simp only [rankLE, Bool.or_eq_true, decide_eq_true_eq]
    intros
    omega
  have ho := List.pairwise_mergeSort ht htot (List.finRange m)
  apply (ho.and (rank w).nodup).imp
  rintro a b ⟨hab, hne⟩
  simp only [rankLE, ahead, decide_eq_true_eq] at hab ⊢
  omega

theorem rank_monotone (w : Fin m → Nat) :
    (rank w).goods.Pairwise (fun a b => w b ≤ w a) := by
  apply (rank_order w).imp
  intro a b hab
  simp only [ahead, decide_eq_true_eq] at hab
  omega

/-- Compute a column from the unsorted valuation table alone. -/
def predecessors (w : Fin m → Nat) (g : Fin m) : Nat :=
  (List.finRange m).countP (fun a => ahead w a g)

theorem index_eq_predecessors (w : Fin m → Nat) (g : Fin m) :
    ((rank w).index g).val = predecessors w g := by
  let j := (rank w).index g
  let xs := (rank w).goods.take j.val
  let ys := (rank w).goods.drop (j.val + 1)
  let p := fun a => ahead w a g
  have hs : (rank w).goods = xs ++ g :: ys := by
    simpa only [j, Ranking.item_index] using (rank w).split j
  have ho := rank_order w
  rw [hs, List.pairwise_append] at ho
  have hx : xs.countP p = xs.length :=
    List.countP_eq_length.mpr (fun a ha => ho.2.2 a ha g (by simp))
  have hy : (g :: ys).countP p = 0 := by
    apply List.countP_eq_zero.mpr
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · simp [p, ahead]
    · have h := (List.pairwise_cons.mp ho.2.1).1 a ha
      simp only [p, ahead, decide_eq_true_eq] at h ⊢
      omega
  have hp : (rank w).goods.Perm (List.finRange m) := List.mergeSort_perm _ _
  change j.val = (List.finRange m).countP p
  rw [← hp.countP_eq p, hs, List.countP_append, hx, hy, Nat.add_zero]
  exact (List.length_take.trans (by rw [(rank w).length, Nat.min_eq_left (Nat.le_of_lt j.isLt)])).symm

/-- Cyclic order with no phantom turns beyond the last good. -/
def cyclic (n : Nat) (orders : Nat → Ranking m) (t : Fin m) : Ranking m := orders (t.val % n)

def byValue (n : Nat) (v : Nat → Fin m → Nat) : Fin m → Ranking m :=
  cyclic n (fun i => rank (v i))

theorem byValue_order (n : Nat) (v : Nat → Fin m → Nat) (t : Fin m) :
    (byValue n v t).goods.Pairwise (fun a b => v (t.val % n) b ≤ v (t.val % n) a) :=
  rank_monotone _

#print axioms rank_order
#print axioms index_eq_predecessors
#print axioms byValue_order

end CCV.Picks
