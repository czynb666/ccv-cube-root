import CCV.Capacity.Products

namespace CCV.Capacity

open CCV.Prefix

variable {M k : Nat} {y : Rat} {xs ys zs : List Rat} {as : List Nat}

/-- Search the finite interval `[0,k]` from the top down. -/
def rounded (M : Nat) (y : Rat) : Nat → Nat
  | 0 => 0
  | i+1 => if y ≤ cap M i then rounded M y i else i+1

theorem rounded_spec (h : y ≤ cap M k) :
    rounded M y k ≤ k ∧ y ≤ cap M (rounded M y k) ∧
    ∀ i, y ≤ cap M i → rounded M y k ≤ i := by
  induction k with
  | zero => exact ⟨Nat.le_refl _, h, fun _ _ => Nat.zero_le _⟩
  | succ k ih =>
    rw [rounded]
    split
    · rename_i hk
      exact ⟨Nat.le.step (ih hk).1, (ih hk).2⟩
    · rename_i hn
      refine ⟨Nat.le_refl _, h, fun i hi => ?_⟩
      exact Nat.lt_of_not_ge (fun he => hn (Rat.le_trans hi (cap_mono he)))

theorem search_bound (hM : 8 ≤ M) (cov : Cover M xs as) (ord : as.Pairwise (· ≥ ·))
    (small : as.length ≤ 4) (move : Products xs ys) (hy : y ∈ ys) :
    y ≤ cap M ((as.take 1).sum + 2*M) := by
  have sub := List.singleton_sublist.mpr hy
  have len : 1 ≤ as.length := by rw [← cov.length, ← move.length]; exact sub.length_le
  have h := move.bound sub (Nat.succ_pos _)
  rw [product, product, Rat.mul_one, List.length_singleton] at h
  have he := elem_bound (l := 1) hM cov ord small (by decide) len
  rw [weight_one] at he
  exact Rat.le_trans h (Rat.le_trans he (cap_mono (by have := edge_one_lt hM as; omega)))

/-- From a chosen sublist remove only zero exponents. `p` is the sum of
the surviving predecessor exponents, so the product comparison is strict. -/
private theorem select_positive (hM : 0 < M) (e : Rat → Nat)
    (minimal : ∀ y ∈ zs, ∀ i, y ≤ cap M i → e y ≤ i) :
    ∃ ws p, ws.Sublist zs ∧ (zs.map (fun z => e z + 1)).sum = p + ws.length + zs.length ∧
      ((ws = [] ∧ p = 0) ∨ (0 < ws.length ∧ weight M ws.length p < product ws)) := by
  induction zs with
  | nil => exact ⟨[], 0, .slnil, rfl, .inl ⟨rfl,rfl⟩⟩
  | cons z zs ih =>
    obtain ⟨ws, p, hs, eq, bound⟩ := ih (fun y hy => minimal _ (List.mem_cons_of_mem _ hy))
    by_cases hz : e z = 0
    · refine ⟨ws, p, .cons z hs, ?_, bound⟩
      rw [List.map_cons, List.sum_cons, List.length_cons, eq, hz]; omega
    have strict : cap M (e z - 1) < z := Rat.not_le.mp fun h => by
      have := minimal z (.head _) _ h
      omega
    have nonneg : 0 ≤ z := Rat.le_of_lt (Rat.not_le.mp fun h =>
      Rat.not_le.mpr (cap_pos hM _) (Rat.le_trans (Rat.le_of_lt strict) h))
    have prev : weight M ws.length p ≤ product ws := by
      rcases bound with ⟨rfl, rfl⟩ | ⟨_, h⟩
      · simp only [weight, product, List.length_nil, Rat.pow_zero, Rat.mul_one]; exact Rat.le_refl
      · exact Rat.le_of_lt h
    refine ⟨z :: ws, e z - 1 + p, .cons_cons z hs, ?_, .inr ⟨Nat.succ_pos _, ?_⟩⟩
    · rw [List.map_cons, List.sum_cons, List.length_cons, List.length_cons, eq]; omega
    · rw [List.length_cons, weight_cons, product]
      exact Rat.not_le.mp fun h => Rat.not_le.mpr
        (Rat.mul_lt_mul_of_pos_right strict (weight_pos hM _ _))
        (Rat.le_trans (Rat.mul_le_mul_of_nonneg_left prev nonneg) h)

def code (M : Nat) (as : List Nat) (y : Rat) := rounded M y ((as.take 1).sum + 2*M) + 1

theorem round_charge (hM : 8 ≤ M) (cov : Cover M xs as) (ord : as.Pairwise (· ≥ ·))
    (size : 0 < as.length) (small : as.length ≤ 4) (move : Products xs ys) :
    Charge M as (ys.map (code M as)) := by
  obtain ⟨zs, hs⟩ := sweep_exists hM size
  refine Charge.of_prefix hs small (by simp only [List.length_map, move.length, cov.length, Nat.le_refl]) ?_
  intro j _ _
  obtain ⟨bs, sub, len, eq⟩ := exists_sublist_top (ys.map (code M as)) j
  obtain ⟨us, sel, rfl⟩ := List.sublist_map_iff.mp sub
  rw [List.length_map] at len
  let e := fun y => rounded M y ((as.take 1).sum + 2*M)
  obtain ⟨ws, p, hws, sum, cases⟩ := select_positive (M := M) (zs := us) (by omega) e
    (fun _ hy => (rounded_spec (search_bound hM cov ord small move (sel.subset hy))).2.2)
  have hw := hws.trans sel
  have n := hws.length_le
  refine ⟨ws.length, by omega, ?_⟩
  rw [← eq, show code M as = fun y => e y + 1 from rfl, sum]
  rcases cases with ⟨rfl,rfl⟩ | ⟨hl,hp⟩
  · simp only [List.length_nil]; omega
  have wl : ws.length ≤ as.length := by rw [← cov.length, ← move.length]; exact hw.length_le
  have bound := Rat.le_trans (move.bound hw hl) (elem_bound hM cov ord small hl wl)
  have le : p < (as.take ws.length).sum + edge (cuts M as) ws.length + 1 :=
    Nat.lt_of_not_ge fun h => Rat.not_le.mpr hp (Rat.le_trans bound (weight_mono M _ h))
  omega

/-- Pointwise correction in the original output order. -/
inductive Paid : List Rat → List Rat → Prop where
  | nil : Paid [] []
  | cons {y z : Rat} {ys zs : List Rat} :
      0 ≤ z → z ≤ y + 2 → Paid ys zs → Paid (y::ys) (z::zs)

theorem round_step (hM : 8 ≤ M) (cov : Cover M xs as) (ord : as.Pairwise (· ≥ ·))
    (size : 0 < as.length) (small : as.length ≤ 4) (move : Products xs ys) (pay : Paid ys zs) :
    ∃ bs, Charge M as bs ∧ Cover M zs bs := by
  refine ⟨_, round_charge hM cov ord size small move, ?_⟩
  have point (y : Rat) (hy : y ∈ ys) : y + 2 ≤ cap M (code M as y) := by
    have h := (rounded_spec (search_bound hM cov ord small move hy)).2.1
    exact Rat.le_trans (Rat.add_le_add_right.mpr h) (cap_bump (by omega) _)
  clear move
  induction pay with
  | nil => exact .nil
  | cons hz hp _ ih =>
    rw [List.map_cons]
    exact .cons hz (Rat.le_trans hp (point _ (.head _)))
      (ih (fun _ hy => point _ (List.mem_cons_of_mem _ hy)))

#print axioms rounded_spec
#print axioms search_bound
#print axioms round_charge
#print axioms round_step

end CCV.Capacity
