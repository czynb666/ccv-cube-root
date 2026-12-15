import Init

namespace CCV.Picks

variable {m n : Nat}

/-- Goods actually picked at turns `t, t+n, ...`, stopping at the first missing turn. -/
private def strideGoods (n : Nat) (pick : Fin m → Fin m) (t : Nat) : List (Fin m) :=
  if ht : t < m ∧ 0 < n then
    pick ⟨t, ht.1⟩ :: strideGoods n pick (t + n)
  else []
termination_by m - t
decreasing_by omega

/-- Agent `i`'s goods in chronological order. Non-agents have empty bundles. -/
def bundle (n : Nat) (pick : Fin m → Fin m) (i : Nat) : List (Fin m) :=
  if i < n then strideGoods n pick i else []

/-- No repeated good in a list, and every good has exactly one valid owner. -/
def IsAllocation (n : Nat) (A : Nat → List (Fin m)) : Prop :=
  (∀ i, (A i).Nodup) ∧ ∀ g, ∃ i, i < n ∧ ∀ j, g ∈ A j ↔ j = i

def bundleValue (w : Fin m → Nat) (goods : List (Fin m)) : Nat :=
  (goods.map w).sum

/-- The envier compares with the full other bundle or with that bundle minus one good. -/
def EF1 (n : Nat) (v : Nat → Fin m → Nat) (A : Nat → List (Fin m)) : Prop :=
  ∀ i j : Nat, i < n → j < n →
    bundleValue (v i) (A j) ≤ bundleValue (v i) (A i) ∨
    ∃ g ∈ A j, bundleValue (v i) ((A j).erase g) ≤ bundleValue (v i) (A i)

private theorem strideGoods_get (hn : 0 < n) (pick : Fin m → Fin m) (t k : Nat) :
    (strideGoods n pick t)[k]? =
      if h : t + n * k < m then some (pick ⟨t + n * k, h⟩) else none := by
  induction k generalizing t with
  | zero =>
    rw [strideGoods]
    by_cases ht : t < m <;> simp [hn, ht]
  | succ k ih =>
    rw [Nat.mul_succ, Nat.add_comm (n * k) n, ← Nat.add_assoc, strideGoods]
    split
    · exact ih (t + n)
    · rw [dite_eq_right (by omega)]
      simp

/-- No padding: the `k`th entry exists exactly when that turn is scheduled. -/
theorem bundle_getElem? (pick : Fin m → Fin m) {i : Nat} (hi : i < n) (k : Nat) :
    (bundle n pick i)[k]? =
      if h : i + n * k < m then some (pick ⟨i + n * k, h⟩) else none := by
  rw [bundle, ite_eq_left hi]
  exact strideGoods_get (by omega) pick i k

theorem mem_bundle_iff (hn : 0 < n) (pick : Fin m → Fin m) (i : Nat) (g : Fin m) :
    g ∈ bundle n pick i ↔ ∃ t : Fin m, t.val % n = i ∧ pick t = g := by
  constructor
  · intro hg
    by_cases hi : i < n
    · obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hg
      rw [bundle_getElem? pick hi] at hk
      split at hk
      · rename_i ht
        exact ⟨⟨_, ht⟩, by simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi],
          Option.some.inj hk⟩
      · contradiction
    · simp [bundle, hi] at hg
  · rintro ⟨t, rfl, rfl⟩
    refine List.mem_iff_getElem?.mpr ⟨t.val / n, ?_⟩
    rw [bundle_getElem? pick (Nat.mod_lt _ hn)]
    simp [Nat.mod_add_div]

private theorem strideGoods_nodup (hn : 0 < n) (pick : Fin m → Fin m)
    (hinj : Function.Injective pick) (t : Nat) : (strideGoods n pick t).Nodup := by
  rw [strideGoods]
  split
  · refine List.nodup_cons.mpr ⟨?_, strideGoods_nodup hn pick hinj (t + n)⟩
    intro hg
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hg
    rw [strideGoods_get hn] at hk
    split at hk
    · have he := congrArg Fin.val (hinj (Option.some.inj hk))
      simp only at he
      omega
    · contradiction
  · simp
termination_by m - t
decreasing_by omega

/-- Bijectivity is needed for the partition property, not the value comparison. -/
theorem bundle_isAllocation (hn : 0 < n) (pick : Fin m → Fin m)
    (h : Function.Injective pick ∧ ∀ g, ∃ t, pick t = g) : IsAllocation n (bundle n pick) := by
  constructor
  · intro i
    rw [bundle]
    split
    · exact strideGoods_nodup hn pick h.1 i
    · simp
  · intro g
    obtain ⟨t, ht⟩ := h.2 g
    refine ⟨t.val % n, Nat.mod_lt _ hn, fun j => ?_⟩
    rw [mem_bundle_iff hn]
    constructor
    · rintro ⟨u, hu, he⟩
      rw [h.1 (he.trans ht.symm)] at hu
      exact hu.symm
    · intro hj
      exact ⟨t, hj.symm, ht⟩

private theorem strideGoods_cons (hn : 0 < n) (pick : Fin m → Fin m) {t : Nat} (ht : t < m) :
    strideGoods n pick t = pick ⟨t, ht⟩ :: strideGoods n pick (t + n) := by
  rw [strideGoods, dite_eq_left ⟨ht, hn⟩]

private theorem strideGoods_tail (n : Nat) (pick : Fin m → Fin m) (t : Nat) :
    (strideGoods n pick t).tail = strideGoods n pick (t + n) := by
  rw [strideGoods]
  split
  · rfl
  · rw [strideGoods, dite_eq_right (by omega)]
    rfl

private theorem bundleValue_cons (w : Fin m → Nat) (g : Fin m) (gs : List (Fin m)) :
    bundleValue w (g :: gs) = w g + bundleValue w gs := by
  simp [bundleValue]

/-- Both comparisons pair two progressions of turns. If the later one ends
first, the unpaired goods of the earlier one have nonnegative value. -/
private theorem strideGoods_value_le (hn : 0 < n) (v : Nat → Fin m → Nat)
    (pick : Fin m → Fin m)
    (h : ∀ t u : Fin m, t < u → v (t.val % n) (pick u) ≤ v (t.val % n) (pick t))
    (s t : Nat) (hst : s < t) :
    bundleValue (v (s % n)) (strideGoods n pick t) ≤
      bundleValue (v (s % n)) (strideGoods n pick s) := by
  by_cases ht : t < m
  · have hs := Nat.lt_trans hst ht
    rw [strideGoods_cons hn pick ht, strideGoods_cons hn pick hs,
      bundleValue_cons, bundleValue_cons]
    refine Nat.add_le_add (h ⟨s, hs⟩ ⟨t, ht⟩ hst) ?_
    have ih := strideGoods_value_le hn v pick h (s + n) (t + n) (by omega)
    rwa [Nat.add_mod_right] at ih
  · rw [strideGoods, dite_eq_right (by omega)]
    simp [bundleValue]
termination_by m - t
decreasing_by omega

/-- The earlier agent weakly prefers its own bundle, pairing equal rounds. -/
theorem earlier_noEnvy (hn : 0 < n) (v : Nat → Fin m → Nat) (pick : Fin m → Fin m)
    (h : ∀ t u : Fin m, t < u → v (t.val % n) (pick u) ≤ v (t.val % n) (pick t))
    {i j : Nat} (hij : i < j) (hj : j < n) :
    bundleValue (v i) (bundle n pick j) ≤ bundleValue (v i) (bundle n pick i) := by
  have hi := Nat.lt_trans hij hj
  rw [bundle, ite_eq_left hj, bundle, ite_eq_left hi]
  simpa only [Nat.mod_eq_of_lt hi] using strideGoods_value_le hn v pick h i j hij

/-- For the later agent, pair each turn with the earlier agent's next turn. -/
theorem later_dropFirst (hn : 0 < n) (v : Nat → Fin m → Nat) (pick : Fin m → Fin m)
    (h : ∀ t u : Fin m, t < u → v (t.val % n) (pick u) ≤ v (t.val % n) (pick t))
    {i j : Nat} (hij : i < j) (hj : j < n) :
    bundleValue (v j) (bundle n pick i).tail ≤ bundleValue (v j) (bundle n pick j) := by
  rw [bundle, ite_eq_left (Nat.lt_trans hij hj), strideGoods_tail, bundle, ite_eq_left hj]
  simpa only [Nat.mod_eq_of_lt hj] using strideGoods_value_le hn v pick h j (i + n) (by omega)

/-- Arbitrary numbers of goods, including an empty or incomplete last round. -/
theorem roundRobin_ef1 (hn : 0 < n) (v : Nat → Fin m → Nat) (pick : Fin m → Fin m)
    (h : ∀ t u : Fin m, t < u → v (t.val % n) (pick u) ≤ v (t.val % n) (pick t)) :
    EF1 n v (bundle n pick) := by
  intro i j hi hj
  rcases Nat.lt_trichotomy i j with hij | rfl | hji
  · exact Or.inl (earlier_noEnvy hn v pick h hij hj)
  · exact Or.inl (Nat.le_refl _)
  · have htail := later_dropFirst hn v pick h hji hi
    cases he : bundle n pick j with
    | nil => rw [he] at htail; exact Or.inl htail
    | cons g gs =>
      rw [he] at htail
      exact Or.inr ⟨g, by simp, by simpa using htail⟩

#print axioms bundle_getElem?
#print axioms mem_bundle_iff
#print axioms bundle_isAllocation
#print axioms earlier_noEnvy
#print axioms later_dropFirst
#print axioms roundRobin_ef1

end CCV.Picks
