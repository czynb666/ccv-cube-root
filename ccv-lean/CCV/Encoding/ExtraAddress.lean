import CCV.Encoding.ExtraTests

namespace CCV.Encoding.Extra.Named

open Words

variable {m w n : Nat} {b : Data m w n} {d : Task m w n}
variable {T I : Word} {t : Nat} {i : Fin w}

/-- `T` and `I` carry the cutoff time and wire, not compilation-time advice. -/
def hit (m w n : Nat) (T I : Word) (j : Nat) : Expr :=
  let k := size m w n
  .and (ult k k (binary j) T) (.and (active m w n j)
    (.or (same k I (lhs m w n j)) (same k I (rhs m w n j))))

/-- The right boundary of the true region is 0 (source) or `j+1` (last write). -/
def since (m w n : Nat) (T I : Word) : Nat → Expr
  | 0 => .lit true
  | q+1 => anyTree n (fun j => if q ≤ j then hit m w n T I j else .lit false)

theorem eval_hit (h : Reads b d) (ht : val b.env (size m w n) T = t)
    (hi : val b.env (size m w n) I = i.val) (j : Fin n) :
    (hit m w n T I j.val).eval b.env = true ↔
      j.val < t ∧ Model.Named.Writes i (d.pair j) := by
  have hk : size m w n ≤ 2 ^ size m w n := Nat.le_of_lt Nat.lt_two_pow_self
  have hj : j.val < 2 ^ size m w n := fits (by omega)
  simp only [hit, Expr.eval, Bool.and_eq_true, Bool.or_eq_true, eval_ult _ hk, val_binary _ hj,
    ht, decide_eq_true_eq, eval_active, eval_same, hi]
  change (_ ∧ (_ ∧ (i.val = b.field (left w j.val) ∨ i.val = b.field (right w n j.val)))) ↔ _
  rw [(h.2.2.2 j).1, (h.2.2.2 j).2]
  simp [Model.Named.Writes, Fin.val_inj]

theorem eval_since (h : Reads b d) (ht : val b.env (size m w n) T = t)
    (hi : val b.env (size m w n) I = i.val) (q : Nat) :
    (since m w n T I (q+1)).eval b.env = true ↔
      ∃ j : Fin n, q ≤ j.val ∧ j.val < t ∧ Model.Named.Writes i (d.pair j) := by
  rw [since, eval_anyTree]
  constructor
  · rintro ⟨j, hj, hv⟩
    split at hv
    next hq => exact ⟨⟨j, hj⟩, hq, (eval_hit h ht hi ⟨j, hj⟩).mp hv⟩
    next => contradiction
  · rintro ⟨j, hq, hw⟩
    exact ⟨j.val, j.isLt, by rw [ite_eq_left hq]; exact (eval_hit h ht hi j).mpr hw⟩

def slot (x : Word) (side : Expr) : Word
  | 0 => side
  | j+1 => x j

theorem val_slot (ρ : Nat → Bool) (x : Word) (side : Expr) (k : Nat) :
    val ρ (k+1) (slot x side) = 2 * val ρ k x + (side.eval ρ).toNat := by
  rw [Nat.add_comm k 1, Wire.split_val]
  have shift : (fun i => slot x side (1+i)) = x := by funext i; rw [Nat.add_comm]; rfl
  rw [shift, Nat.add_comm (2 * _)]
  simp [val, slot]

/-- Compaction matters here: skipped self-pairs allocate no ports. -/
def rank (m w n j : Nat) : Word :=
  let k := size m w n
  add k (binary w) (Counter.sumBits k j (active m w n))

def candidate (m w n : Nat) (I : Word) : Nat → Word
  | 0 => slot I (.lit false)
  | j+1 => if j < n then slot (rank m w n j) (.not (same (size m w n) I (lhs m w n j)))
           else binary 0

theorem val_rank (h : Reads b d) {j : Nat} (hj : j ≤ n) :
    val b.env (size m w n) (rank m w n j) = w + Model.Named.count (d.steps.take j) := by
  have hk : size m w n ≤ 2 ^ size m w n := Nat.le_of_lt Nat.lt_two_pow_self
  have hw : w < 2 ^ size m w n := fits (by omega)
  have hj' : j ≤ 2 ^ size m w n := Nat.le_of_lt (fits (by omega))
  have bound := Model.Named.count_le_length (d.steps.take j)
  rw [List.length_take, Task.steps_length] at bound
  have hc : w + Model.Named.count (d.steps.take j) < 2 ^ size m w n := fits (by omega)
  have hs : Model.Named.count (d.steps.take j) < 2 ^ size m w n := by omega
  rw [rank, val_add _ hk, val_binary _ hw,
    Wire.narrow b.env _ (Nat.le_succ (size m w n)), Counter.val_sumBits _ hj',
    ones_active, h.count_take hj, Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt hc]

theorem val_candidate (h : Reads b d) (hi : val b.env (size m w n) I = i.val)
    (j : Fin n) (hw : Model.Named.Writes i (d.pair j)) :
    val b.env (size m w n + 1) (candidate m w n I (j.val+1)) = d.loc (j.val+1) i := by
  have hs : (same (size m w n) I (lhs m w n j.val)).eval b.env = true ↔ i = (d.pair j).1 := by
    rw [eval_same, hi]
    change i.val = b.field (left w j.val) ↔ _
    rw [(h.2.2.2 j).1, Fin.val_inj]
  rw [candidate, ite_eq_left j.isLt, val_slot, val_rank h (Nat.le_of_lt j.isLt), Expr.eval,
    Task.loc, Task.take_succ d j.isLt, Model.Named.port_snoc, ite_eq_right hw.1]
  by_cases he : i = (d.pair j).1
  · rw [ite_eq_left he, hs.mpr he]; simp
  · have hr := hw.2.resolve_left he
    rw [ite_eq_right he, ite_eq_left hr, Bool.eq_false_iff.mpr (fun e => he (hs.mp e))]
    rfl

theorem Task.skip (d : Task m w n) {a t : Nat} {i : Fin w} (ha : a ≤ t) (ht : t ≤ n)
    (hn : ∀ j : Fin n, a ≤ j.val → j.val < t → ¬ Model.Named.Writes i (d.pair j)) :
    d.loc t i = d.loc a i := by
  induction t with
  | zero => rw [show a = 0 by omega]
  | succ t ih =>
    by_cases e : a = t+1
    · rw [e]
    have no := hn ⟨t, ht⟩ (by change a ≤ t; omega) (Nat.lt_succ_self t)
    have prev := ih (by omega) (by omega) (fun j hj h' => hn j hj (by omega))
    unfold Task.loc at *
    rw [Task.take_succ d ht, Model.Named.port_unchanged _ _ _ (by simpa using no), prev]

def address (m w n : Nat) (T I : Word) : Word :=
  Wire.pick (since m w n T I) (candidate m w n I) (size m w n) 0

theorem val_address (h : Reads b d) (ht : val b.env (size m w n) T = t) (htn : t ≤ n)
    (hi : val b.env (size m w n) I = i.val) :
    val b.env (size m w n + 1) (address m w n T I) = d.loc t i := by
  have stop : (since m w n T I (0 + 2 ^ size m w n)).eval b.env = false := by
    have hn : n < 2 ^ size m w n := fits (by omega)
    rw [Nat.zero_add, ← Nat.sub_add_cancel (show 1 ≤ 2 ^ size m w n by omega)]
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨j, hj, _, _⟩ := (eval_since h ht hi _).mp yes
    omega
  obtain ⟨q, _, _, yes, no, eq⟩ := Wire.pick_val b.env (since m w n T I)
    (candidate m w n I) (size m w n + 1) (size m w n) 0 rfl stop
  have none : ∀ j : Fin n, q ≤ j.val → j.val < t → ¬ Model.Named.Writes i (d.pair j) := by
    intro j hq hj hw
    exact Bool.eq_false_iff.mp no ((eval_since h ht hi q).mpr ⟨j, hq, hj, hw⟩)
  rw [address, eq]
  cases q with
  | zero =>
    rw [d.skip (Nat.zero_le t) htn none, candidate, val_slot, hi]
    rfl
  | succ q =>
    obtain ⟨j, hq, hj, hw⟩ := (eval_since h ht hi q).mp yes
    have hle : ¬ q+1 ≤ j.val := fun h' => none j h' hj hw
    obtain rfl : q = j.val := by omega
    rw [d.skip hj htn none, val_candidate h hi j hw]

theorem depth_hit (hT : Shallow (size m w n) T 0) (hI : Shallow (size m w n) I 0) (j : Nat) :
    (hit m w n T I j).depth ≤ 2 * size m w n + 8 := by
  have := depth_ult (size m w n) (binary_depth j _) hT
  have := depth_active m w n j
  have := depth_same hI (col_depth m w n (left w j))
  have := depth_same hI (col_depth m w n (right w n j))
  simp only [hit, Expr.depth, lhs, rhs]
  omega

theorem depth_since (hT : Shallow (size m w n) T 0) (hI : Shallow (size m w n) I 0) (q : Nat) :
    (since m w n T I q).depth ≤ 3 * size m w n + 8 := by
  cases q with
  | zero => exact Nat.zero_le _
  | succ q =>
    have hn : n ≤ 2 ^ size m w n := Nat.le_of_lt (fits (by omega))
    rw [since, show 3 * size m w n + 8 = 2 * size m w n + 8 + size m w n by omega]
    apply depth_anyTree_of_le hn
    intro j _
    split
    · exact depth_hit hT hI j
    · exact Nat.zero_le _

theorem depth_rank (m w n j : Nat) : Shallow (size m w n) (rank m w n j) (12 * size m w n + 14) := by
  have hk : size m w n ≤ 2 ^ size m w n := Nat.le_of_lt Nat.lt_two_pow_self
  have hs := Counter.depth_sumBits (size m w n) (n := j) (f := active m w n)
    (fun i _ => depth_active m w n i)
  have hs' : Shallow (size m w n) (Counter.sumBits (size m w n) j (active m w n))
      (2 * size m w n + 6 + size m w n * 8 + 4) := fun i hi => hs i (by omega)
  exact (shallow_add hk ((binary_depth w _).mono (Nat.zero_le _)) hs').mono (by omega)

theorem depth_candidate (hI : Shallow (size m w n) I 0) (q : Nat) :
    Shallow (size m w n + 1) (candidate m w n I q) (12 * size m w n + 14) := by
  cases q with
  | zero =>
    rintro (_ | i) hi
    · exact Nat.zero_le _
    · exact Nat.le_trans (hI i (by omega)) (Nat.zero_le _)
  | succ q =>
    rw [candidate]
    split
    · rintro (_ | i) hi
      · exact Nat.le_trans (Nat.succ_le_succ (depth_same hI (col_depth m w n _))) (by omega)
      · exact depth_rank m w n q i (by omega)
    · exact (binary_depth 0 _).mono (Nat.zero_le _)

theorem depth_address (hT : Shallow (size m w n) T 0) (hI : Shallow (size m w n) I 0) :
    Shallow (size m w n + 1) (address m w n T I) (15 * size m w n + 14) := by
  have hs : ∀ q, (since m w n T I q).depth ≤ 12 * size m w n + 14 :=
    fun q => Nat.le_trans (depth_since hT hI q) (by omega)
  exact (Wire.pick_depth hs (depth_candidate hI) (size m w n) 0).mono (by omega)

#print axioms val_rank
#print axioms val_address
#print axioms depth_address

end CCV.Encoding.Extra.Named
