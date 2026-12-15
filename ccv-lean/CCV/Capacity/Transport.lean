import CCV.Capacity.Round

namespace CCV.Capacity

open CCV.Prefix

variable {M : Nat} {xs ys zs : List Rat} {as bs : List Nat}

theorem Cover.append (h : Cover M xs as) (g : Cover M ys bs) :
    Cover M (xs ++ ys) (as ++ bs) := by
  induction h with
  | nil => exact g
  | cons hx ha _ ih => exact .cons hx ha ih

theorem Cover.split (h : Cover M (xs ++ ys) as) :
    ∃ cs ds, as = cs ++ ds ∧ Cover M xs cs ∧ Cover M ys ds := by
  induction xs generalizing as with
  | nil => exact ⟨[], as, rfl, .nil, h⟩
  | cons x xs ih =>
    rw [List.cons_append] at h
    cases h with
    | cons hx ha tail =>
      obtain ⟨cs,ds,rfl,hc,hd⟩ := ih tail
      exact ⟨_,_,rfl,.cons hx ha hc,hd⟩

theorem Cover.mem (h : Cover M xs as) {x : Rat} (hx : x ∈ xs) :
    ∃ a ∈ as, x ≤ cap M a := by
  induction h with
  | nil => contradiction
  | cons _ ha _ ih =>
    rcases List.mem_cons.mp hx with rfl | hi
    · exact ⟨_, .head _, ha⟩
    obtain ⟨a, h, k⟩ := ih hi
    exact ⟨a, List.mem_cons_of_mem _ h, k⟩

theorem Cover.permute (h : Cover M xs as) (p : xs.Perm ys) :
    ∃ bs, as.Perm bs ∧ Cover M ys bs := by
  induction p generalizing as with
  | nil => exact ⟨_, .refl _, h⟩
  | cons x _ ih =>
    cases h with
    | cons hx ha tail =>
      obtain ⟨bs,q,k⟩ := ih tail
      exact ⟨_, .cons _ q, .cons hx ha k⟩
  | swap x y xs =>
    cases h with
    | cons hy hb tail =>
      cases tail with
      | cons hx ha tail => exact ⟨_, .swap .., .cons hx ha (.cons hy hb tail)⟩
  | trans _ _ ih jh =>
    obtain ⟨_,q,k⟩ := ih h
    obtain ⟨_,r,k'⟩ := jh k
    exact ⟨_, q.trans r, k'⟩

private theorem Cover.reindex (h : Cover M xs as) (p : as.Perm bs) :
    ∃ ys, xs.Perm ys ∧ Cover M ys bs := by
  induction p generalizing xs with
  | nil => exact ⟨_, .refl _, h⟩
  | cons a _ ih =>
    cases h with
    | cons hx ha tail =>
      obtain ⟨ys,q,k⟩ := ih tail
      exact ⟨_, .cons _ q, .cons hx ha k⟩
  | swap a b as =>
    cases h with
    | cons hy hb tail =>
      cases tail with
      | cons hx ha tail => exact ⟨_, .swap .., .cons hx ha (.cons hy hb tail)⟩
  | trans _ _ ih jh =>
    obtain ⟨_,q,k⟩ := ih h
    obtain ⟨_,r,k'⟩ := jh k
    exact ⟨_, q.trans r, k'⟩

private theorem elem_perm (p : xs.Perm ys) (k : Nat) : elem k xs = elem k ys := by
  induction p generalizing k with
  | nil => rfl
  | cons x _ ih => cases k with
    | zero => rfl
    | succ k => rw [elem, elem, ih k, ih (k+1)]
  | swap x y xs =>
    match k with
    | 0 => rfl
    | 1 | _+2 => simp only [elem]; grind
  | trans _ _ ih jh => exact (ih k).trans (jh k)

theorem Products.permute (h : Products xs ys) (p : xs.Perm zs) : Products zs ys := by
  refine ⟨h.length.trans p.length_eq, ?_, ?_⟩
  · rw [← elem_full zs, ← elem_perm p, ← p.length_eq, elem_full]; exact h.total
  · intro ws hw hp hl
    rw [← elem_perm p]
    exact h.part ws hw hp (by rwa [p.length_eq])

/-- Sort the certificates, permuting the corresponding inputs, never changing
the order of the charged outputs. Equal inputs remain separate occurrences. -/
theorem rational_charge (hM : 8 ≤ M) (cov : Cover M xs as) (size : 0 < xs.length)
    (small : xs.length ≤ 4) (move : Products xs ys) (pay : Paid ys zs) :
    ∃ cs ds, as.Perm cs ∧ Charge M cs ds ∧ Cover M zs ds := by
  let geq := fun a b : Nat => decide (a ≥ b)
  have ord : (as.mergeSort geq).Pairwise (· ≥ ·) := by
    have trans : ∀ a b c, geq a b → geq b c → geq a c := by
      simp only [geq, decide_eq_true_eq]; intros; omega
    have total : ∀ a b, (geq a b || geq b a) = true := by
      simp only [geq, Bool.or_eq_true, decide_eq_true_eq]; intros; omega
    simpa only [geq, decide_eq_true_eq] using List.pairwise_mergeSort trans total as
  have p := (List.mergeSort_perm as geq).symm
  obtain ⟨inputs, ps, h⟩ := cov.reindex p
  have e := cov.length.trans p.length_eq
  obtain ⟨ds, charge, covered⟩ := round_step hM h ord (by rwa [← e]) (by rwa [← e])
    (move.permute ps) pay
  exact ⟨_, ds, p, charge, covered⟩

#print axioms rational_charge

end CCV.Capacity
