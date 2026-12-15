import CCV.Replay.GenFacts

namespace CCV.Replay.GenExample

/-- The only size parameter is the height, supplied in binary. -/
def params (h : Nat) := word (h.log2 + 1) h

def op (h : Nat) : Op := if decide (h % 2 = 1) then .and else .or

/-- Complete tree, numbered in layers from the leaves up. The all-ones
    address is unused. -/
def tree (h : Nat) : Dag where
  size := 2 * 2 ^ h - 1
  inputs := 2 ^ h
  gate i := if i < 2 ^ h then .inp i else
    .bin (op h) (2 * (i - 2 ^ h)) (2 * (i - 2 ^ h) + 1)
  wf := by
    intro i hi
    split <;> simp only [Gate.Valid] <;> omega

private def binary (symbol : Option Bool) : Tag :=
  .bin (if symbol.getD false then .and else .or)

/-- 0 reverses the address to expose the high bit. 1 drains the scratch stack
    for a tag-only reply; 2 restores a leaf address. 3 restores the low bits
    and pushes the branch bit, then 4 returns the child address. -/
def machine : Gen where
  states := 5
  first := 0
  table k q symbol a b :=
    match k.val with
    | 0 =>
      match a with
      | some v => .go 0 .stay .pop (.push v)
      | none =>
        match b with
        | some true =>
          match q with
          | none => .go 1 .stay .keep .pop
          | some _ => .go 3 .stay .keep .pop
        | _ => .go 2 .stay .keep .keep
    | 1 =>
      match b with
      | some _ => .go 1 .stay .keep .pop
      | none => .finish (binary symbol)
    | 2 =>
      match b with
      | some v => .go 2 .stay (.push v) .pop
      | none => .finish .inp
    | 3 =>
      match b with
      | some v => .go 3 .stay (.push v) .pop
      | none => .go 4 .stay (.push (q.getD false)) .keep
    | _ => .finish (binary symbol)

private def cfg (h : Nat) (q : Option Bool) (k : Fin 5) (a b : List Bool) : machine.Cfg :=
  .active (params h) (params h) q k a b

private abbrev Path := Run machine.step machine.cost

private theorem collect (h : Nat) (q : Option Bool) (a b : List Bool) {s : Nat}
    (hs : a.length + b.length ≤ s) :
    Path s (cfg h q 0 a b) (cfg h q 0 [] (a.reverse ++ b)) := by
  induction a generalizing b with
  | nil => exact .refl hs
  | cons v a ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact .cons rfl hs (ih (v :: b) (by simp only [List.length_cons] at *; omega))

private theorem drain (h : Nat) (b : List Bool) {s : Nat} (hs : b.length ≤ s) :
    Path s (cfg h none 1 [] b) (machine.stop (.bin (op h)) []) := by
  induction b with
  | nil => exact .single rfl (Nat.zero_le _) (Nat.zero_le _)
  | cons v b ih =>
    exact .cons rfl (by simpa [cfg, Gen.cost] using hs) (ih (by simp at hs; omega))

private theorem restore (h : Nat) (q : Option Bool) (a b : List Bool) {s : Nat}
    (hs : a.length + b.length ≤ s) :
    Path s (cfg h q 2 a b) (machine.stop .inp (b.reverse ++ a)) := by
  induction b generalizing a with
  | nil => exact .single rfl hs hs
  | cons v b ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact .cons rfl hs (ih (v :: a) (by simp only [List.length_cons] at *; omega))

private theorem shift (h : Nat) (q : Bool) (a b : List Bool) {s : Nat}
    (hs : a.length + b.length + 1 ≤ s) :
    Path s (cfg h (some q) 3 a b) (machine.stop (.bin (op h)) (q :: (b.reverse ++ a))) := by
  have hc : machine.cost (cfg h (some q) 3 a b) ≤ s := Nat.le_of_succ_le hs
  induction b generalizing a with
  | nil =>
    exact .cons (u := cfg h (some q) 4 (q :: a) []) rfl hc (.single rfl hs hs)
  | cons v b ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    have ht : (v :: a).length + b.length + 1 ≤ s := by simp only [List.length_cons] at *; omega
    exact .cons rfl hc (ih (v :: a) ht (Nat.le_of_succ_le ht))

private theorem leaf (h : Nat) (q : Option Bool) (xs : List Bool) :
    Path (xs.length + 1) (machine.start (params h) q (xs ++ [false]))
      (machine.stop .inp (xs ++ [false])) := by
  have r := collect h q (xs ++ [false]) [] (s := xs.length + 1) (by simp)
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.append_nil] at r
  apply r.trans
  have t := restore h q [] (false :: xs.reverse) (s := xs.length + 1) (by simp)
  simp only [List.reverse_cons, List.reverse_reverse, List.append_nil] at t
  exact .cons rfl (by simp [cfg, Gen.cost]) t

private theorem node (h : Nat) (q : Option Bool) (xs : List Bool) :
    Path (xs.length + 1) (machine.start (params h) q (xs ++ [true]))
      (machine.stop (.bin (op h)) (match q with | none => [] | some b => b :: xs)) := by
  have r := collect h q (xs ++ [true]) [] (s := xs.length + 1) (by simp)
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.append_nil] at r
  apply r.trans
  cases q with
  | none => exact .cons rfl (by simp [cfg, Gen.cost]) (drain h xs.reverse (by simp))
  | some q =>
    have t := shift h q [] xs.reverse (s := xs.length + 1) (by simp)
    simp only [List.reverse_reverse, List.append_nil] at t
    exact .cons rfl (by simp [cfg, Gen.cost]) t

private theorem high_bit (b : Bool) {k i : Nat} (hi : i < 2 ^ k) :
    word (k + 1) (i + if b then 2 ^ k else 0) = word k i ++ [b] := by
  induction k generalizing i with
  | zero =>
    change i < 1 at hi
    have : i = 0 := by omega
    subst i
    cases b <;> rfl
  | succ k ih =>
    rw [Nat.pow_succ] at hi
    have hm : (i + if b then 2 ^ (k + 1) else 0) % 2 = i % 2 := by
      cases b <;> simp [Nat.pow_succ] <;> omega
    have hd : (i + if b then 2 ^ (k + 1) else 0) / 2 = i / 2 + if b then 2 ^ k else 0 := by
      cases b <;> simp [Nat.pow_succ] <;> omega
    rw [word, hm, hd, ih (show i / 2 < 2 ^ k by omega)]
    rfl

private theorem low_bit (k i : Nat) (b : Bool) :
    word (k + 1) (if b then 2 * i + 1 else 2 * i) = b :: word k i := by
  have hm : (if b then 2 * i + 1 else 2 * i) % 2 = b.toNat := by cases b <;> simp <;> omega
  have hd : (if b then 2 * i + 1 else 2 * i) / 2 = i := by cases b <;> simp <;> omega
  rw [word, hm, hd]
  cases b <;> rfl

theorem params_value (h : Nat) : num (params h) = h := num_word Nat.lt_log2_self

theorem fits (h : Nat) : (tree h).size ≤ 2 ^ (h + 1) ∧ (tree h).inputs ≤ 2 ^ (h + 1) := by
  simp only [tree, Nat.pow_succ]
  omega

/-- One fixed machine for every height; the input address itself costs `h+1`. -/
theorem realizes (h : Nat) : machine.Realizes (params h) (tree h) (h + 1) (h + 1) := by
  intro i hi q
  change i < 2 * 2 ^ h - 1 at hi
  by_cases he : i < 2 ^ h
  · have hw := high_bit false he
    simp only [Bool.false_eq_true, ite_false, Nat.add_zero] at hw
    have r := leaf h q (word h i)
    rw [length_word, ← hw] at r
    simpa only [tree, ite_eq_left he, Gate.tag, Gate.out] using r
  · have hj : i - 2 ^ h < 2 ^ h := by omega
    have hw := high_bit true hj
    simp only [ite_true, Nat.sub_add_cancel (Nat.le_of_not_gt he)] at hw
    have r := node h q (word h (i - 2 ^ h))
    rw [length_word, ← hw] at r
    cases q with
    | none => simpa only [tree, ite_eq_right he, Gate.tag, Gate.out] using r
    | some b => simpa only [tree, ite_eq_right he, Gate.tag, Gate.out, low_bit] using r

theorem exact_peak (h i : Nat) (hi : i < (tree h).size) (q : Option Bool) :
    let s := machine.start (params h) q (word (h + 1) i)
    let gate := (tree h).gate i
    ∃ n, Run.iter machine.step s n = some (machine.stop gate.tag (gate.out (h + 1) q)) ∧
      Run.peak machine.step machine.cost s n = h + 1 := by
  intro s gate
  obtain ⟨n, ht, hb⟩ := (realizes h i hi q).to_iter
  refine ⟨n, ht, Nat.le_antisymm hb ?_⟩
  have h0 : machine.cost s ≤ Run.peak machine.step machine.cost s n :=
    Run.le_peak (Nat.zero_le n) rfl
  simpa [s] using h0

theorem log_inputs (h : Nat) : (tree h).inputs.log2 = h := by
  change (2 ^ h).log2 = h
  have hp : 0 < 2 ^ h := Nat.pow_pos (by decide)
  have lo := (Nat.le_log2 (Nat.ne_of_gt hp)).mpr (Nat.le_refl (2 ^ h))
  have hi := (Nat.log2_lt (Nat.ne_of_gt hp)).mpr
    (show 2 ^ h < 2 ^ (h + 1) by rw [Nat.pow_succ]; omega)
  omega

def root (h : Nat) := 2 * 2 ^ h - 2

theorem root_lt (h : Nat) : root h < (tree h).size := by
  have hp : 0 < 2 ^ h := Nat.pow_pos (by decide)
  simp only [root, tree]
  omega

/-- Semantics without gate numbers: a height-`k` reduction on block `j`. -/
def reduce (o : Op) (x : List Bool) : Nat → Nat → Bool
  | 0, j => x[j]?.getD false
  | k + 1, j => o.eval (reduce o x k (2 * j)) (reduce o x k (2 * j + 1))

private theorem double (m k : Nat) : m * 2 ^ (k + 1) = 2 * m * 2 ^ k := by
  rw [Nat.pow_succ, Nat.mul_assoc 2, Nat.mul_comm 2, Nat.mul_assoc]

private def index (h m j : Nat) := 2 * 2 ^ h - 2 * m + j

/-- A layer with `m` nodes at distance `k` from the leaves. -/
private theorem layer (h : Nat) (x : List Bool) (k m j : Nat)
    (hm : m * 2 ^ k = 2 ^ h) (hj : j < m) :
    (tree h).depth (index h m j) = k ∧ (tree h).eval x (index h m j) = reduce (op h) x k j := by
  induction k generalizing m j with
  | zero =>
    simp only [Nat.pow_zero, Nat.mul_one] at hm
    subst m
    have hi : j < (tree h).size := by simp only [tree]; omega
    have hg : (tree h).gate j = .inp j := by simp only [tree, ite_eq_left hj]
    simp only [index, Nat.sub_self, Nat.zero_add]
    exact ⟨(tree h).depth_inp hi hg, (tree h).eval_inp x hi hg⟩
  | succ k ih =>
    rw [double] at hm
    have hm' : 2 * m ≤ 2 ^ h := by
      have hp : 1 ≤ 2 ^ k := Nat.pow_pos (by decide)
      simpa only [Nat.mul_one, hm] using Nat.mul_le_mul_left (2 * m) hp
    have hi : index h m j < (tree h).size := by simp only [index, tree]; omega
    have he : ¬ index h m j < 2 ^ h := by unfold index; omega
    have hg : (tree h).gate (index h m j) =
        .bin (op h) (index h (2 * m) (2 * j)) (index h (2 * m) (2 * j + 1)) := by
      simp only [tree, ite_eq_right he]
      unfold index
      congr 1 <;> omega
    have l := ih (2 * m) (2 * j) hm (by omega)
    have r := ih (2 * m) (2 * j + 1) hm (by omega)
    rw [(tree h).depth_bin hi hg, (tree h).eval_bin x hi hg, l.1, r.1, l.2, r.2, Nat.max_self]
    exact ⟨rfl, rfl⟩

theorem root_spec (h : Nat) (x : List Bool) :
    (tree h).depth (root h) = h ∧ (tree h).eval x (root h) = reduce (op h) x h 0 :=
  layer h x h 1 0 (Nat.one_mul _) (Nat.zero_lt_succ _)

private theorem reduce_hit (o : Op) (v : Bool)
    (hv : ∀ a b, o.eval a b = v ↔ a = v ∨ b = v) (x : List Bool) (k j : Nat) :
    reduce o x k j = v ↔
      ∃ i, j * 2 ^ k ≤ i ∧ i < (j + 1) * 2 ^ k ∧ x[i]?.getD false = v := by
  induction k generalizing j with
  | zero =>
    simp only [reduce, Nat.pow_zero, Nat.mul_one]
    constructor
    · exact fun e => ⟨j, Nat.le_refl _, Nat.lt_succ_self _, e⟩
    · rintro ⟨i, lo, hi, e⟩
      have : i = j := by omega
      subst i
      exact e
  | succ k ih =>
    rw [reduce, hv, ih, ih, double, double, show 2 * (j + 1) = 2 * j + 1 + 1 by omega]
    have hl := Nat.mul_le_mul_right (2 ^ k) (Nat.le_succ (2 * j))
    have hr := Nat.mul_le_mul_right (2 ^ k) (Nat.le_succ (2 * j + 1))
    constructor
    · rintro (⟨i, a, b, e⟩ | ⟨i, a, b, e⟩)
      · exact ⟨i, a, Nat.lt_of_lt_of_le b hr, e⟩
      · exact ⟨i, Nat.le_trans hl a, b, e⟩
    · rintro ⟨i, a, b, e⟩
      cases Nat.lt_or_ge i ((2 * j + 1) * 2 ^ k) with
      | inl c => exact Or.inl ⟨i, a, c, e⟩
      | inr c => exact Or.inr ⟨i, c, b, e⟩

/-- For even heights an OR detects any true input; for odd heights an AND
    detects any false input. Every source in the layer participates. -/
theorem root_hit (h : Nat) (x : List Bool) :
    let v := !(decide (h % 2 = 1))
    (tree h).eval x (root h) = v ↔ ∃ i, i < 2 ^ h ∧ x[i]?.getD false = v := by
  intro v
  have hv : ∀ a b, (op h).eval a b = v ↔ a = v ∨ b = v := by
    intro a b
    unfold op v
    cases decide (h % 2 = 1) <;> cases a <;> cases b <;> decide
  rw [(root_spec h x).2]
  simpa using reduce_hit (op h) v hv x h 0

#print axioms realizes
#print axioms exact_peak
#print axioms log_inputs
#print axioms root_spec
#print axioms root_hit

end CCV.Replay.GenExample
