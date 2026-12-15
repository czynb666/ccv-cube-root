import CCV.MixedSchedule.BootRound

namespace CCV.MixedSchedule.Boot

open Encoding.Extra.Mixed MixedInput

variable {m P a : Nat} (hn : 3 ≤ a+1) {u : Data m P (a+1)}

def base (u : Data m P (a+1)) (r : Nat) := startAt P (output u) r

def block (u : Data m P (a+1)) (r : Fin P) := Congruence.Boot.chunk hn (records u r)

theorem base_zero (ha : ok u = true) : base u 0 = 0 := by
  rw [base, startAt_eq (accepted ha).1 (Nat.zero_le _), Lift.Mixed.row_count]
  rfl

theorem block_length (u : Data m P (a+1)) (r : Fin P) :
    (block hn u r).length = (chunk u r).length := by
  rw [block, Congruence.Boot.chunk_length, chunk, Local.length, Lift.Mixed.size_eq]

theorem base_step (ha : ok u = true) (r : Fin P) :
    base u (r.val+1) = base u r.val + (block hn u r).length := by
  obtain ⟨hr, _, hw⟩ := accepted ha
  rw [base, base, startAt_eq hr r.isLt, startAt_eq hr (Nat.le_of_lt r.isLt),
    chunk_step hr hw r, List.length_append, block_length]

theorem base_end (ha : ok u = true) : base u P = (boot hn u).length := by
  rw [base, (totals (accepted ha).1).2, Lift.Mixed.row_count, boot, Congruence.Boot.table_length]

theorem boot_bound (u : Data m P (a+1)) : (boot hn u).length ≤ 17*P := by
  have h := Lift.Mixed.row_bound u.input (List.ofFn (records u))
  rw [List.length_ofFn, Lift.Mixed.row_count] at h
  rw [boot, Congruence.Boot.table_length]
  exact h

include hn in
private theorem base_mono (ha : ok u = true) {s t : Nat} (hst : s ≤ t) (ht : t ≤ P) :
    base u s ≤ base u t := by
  induction t with
  | zero => rw [show s = 0 by omega]; exact Nat.le_refl _
  | succ t ih =>
    by_cases h : s = t+1
    · rw [h]; exact Nat.le_refl _
    rw [base_step hn ha ⟨t,ht⟩]
    exact Nat.le_trans (ih (by omega) (by omega)) (Nat.le_add_right _ _)

/-- Zero-length records advance no address. Every physical row has a local slot. -/
theorem cover (ha : ok u = true) {i : Nat} (hi : i < (boot hn u).length) :
    ∃ r : Fin P, ∃ j : Fin 17, base u r + j.val = i ∧ j.val < (block hn u r).length := by
  rw [← base_end hn ha] at hi
  suffices ∀ t, t ≤ P → i < base u t →
      ∃ r : Fin P, ∃ j : Fin 17, base u r + j.val = i ∧ j.val < (block hn u r).length from
    this P (Nat.le_refl _) hi
  intro t ht h
  induction t with
  | zero => rw [base_zero ha] at h; omega
  | succ t ih =>
    by_cases he : i < base u t
    · exact ih (by omega) he
    let r : Fin P := ⟨t, ht⟩
    rw [base_step hn ha r] at h
    change i < base u t + (block hn u r).length at h
    have hj : i - base u t < (block hn u r).length := by omega
    have hb : (block hn u r).length ≤ 17 := Congruence.Boot.chunk_bound hn _
    exact ⟨r, ⟨_, Nat.lt_of_lt_of_le hj hb⟩, Nat.add_sub_of_le (Nat.le_of_not_gt he), hj⟩

theorem unique_slot (ha : ok u = true) {r s : Fin P} {j k : Nat}
    (hj : j < (block hn u r).length) (hk : k < (block hn u s).length)
    (he : base u r + j = base u s + k) : r = s ∧ j = k := by
  rcases Nat.lt_trichotomy r.val s.val with h | h | h
  · have hb := base_mono hn ha h (Nat.le_of_lt s.isLt)
    rw [base_step hn ha r] at hb
    omega
  · obtain rfl := Fin.ext h
    exact ⟨rfl, Nat.add_left_cancel he⟩
  · have hb := base_mono hn ha h (Nat.le_of_lt r.isLt)
    rw [base_step hn ha s] at hb
    omega

/-- The test uses just one prefix pin, with a static guard against truncated subtraction. -/
def hit (u : Data m P (a+1)) (i : Fin (pad P)) (r : Fin P) (j : Fin 17) : Bool :=
  decide (j.val ≤ i.val) && output u (3*P+1+r.val) (i.val-j.val)

theorem hit_iff (ha : ok u = true) (i : Fin (pad P)) (r : Fin P) (j : Fin 17) :
    hit u i r j = true ↔ base u r + j.val = i.val := by
  have h := (accepted ha).1
  have hi : i.val - j.val ≤ 17*P := by have := i.isLt; unfold pad at this; omega
  rw [hit, Bool.and_eq_true, decide_eq_true_eq, start_iff h (Nat.le_of_lt r.isLt) hi,
    base, startAt_eq h (Nat.le_of_lt r.isLt)]
  omega

def orBits {n : Nat} (f : Fin n → Bool) := (List.ofFn f).any id

theorem orBits_iff {n : Nat} (f : Fin n → Bool) : orBits f = true ↔ ∃ i, f i = true := by
  simp [orBits, List.mem_ofFn]

def select (u : Data m P (a+1)) (i : Fin (pad P)) (f : Option (Spin.Coordinates.Data a) → Bool) : Bool :=
  orBits fun r : Fin P => orBits fun j : Fin 17 =>
    hit u i r j && f (block hn u r)[j.val]?.join

theorem locate (ha : ok u = true) {i : Nat} {r : Fin P} {j : Fin 17}
    (e : base u r + j.val = i) (hj : j.val < (block hn u r).length) :
    (boot hn u)[i]? = (block hn u r)[j.val]? := by
  rw [← e]
  rw [block_length] at hj
  exact boot_at hn u ha r hj

/-- Padded candidates can share an address with a real row. Their bits must be neutral. -/
theorem select_eq (ha : ok u = true) (i : Fin (pad P))
    (f : Option (Spin.Coordinates.Data a) → Bool) (hf : f none = false) :
    select hn u i f = f (boot hn u)[i.val]?.join := by
  apply Bool.eq_iff_iff.mpr
  simp only [select, orBits_iff, Bool.and_eq_true, hit_iff ha]
  constructor
  · rintro ⟨r, j, he, hb⟩
    by_cases hj : j.val < (block hn u r).length
    · rwa [locate hn ha he hj]
    simp [List.getElem?_eq_none (Nat.le_of_not_gt hj), hf] at hb
  · intro hb
    by_cases hi : i.val < (boot hn u).length
    · obtain ⟨r, j, he, hj⟩ := cover hn ha hi
      rw [locate hn ha he hj] at hb
      exact ⟨r, j, he, hb⟩
    simp [List.getElem?_eq_none (Nat.le_of_not_gt hi), hf] at hb

/-- Each record contributes exactly seventeen candidates, zero beyond its own block. -/
def bit (u : Data m P (a+1)) (i : Fin (pad P)) (c : Fin (a+1)) (k : Nat) : Bool :=
  select hn u i fun v => (localWord P v c).getLsbD k

def bank (u : Data m P (a+1)) : Bank P (a+1) :=
  fun i c => word (width P (a+1)) (bit hn u i c)

theorem bit_eq (u : Data m P (a+1)) (ha : ok u = true) (i : Fin (pad P)) (c : Fin (a+1)) (k : Nat) :
    bit hn u i c k = (localWord P (boot hn u)[i.val]?.join c).getLsbD k := by
  exact select_eq hn ha i (fun v => (localWord P v c).getLsbD k) (by simp [localWord_none])

theorem bank_eq (u : Data m P (a+1)) (ha : ok u = true) :
    bank hn u = fun i => packCell P (rounded P ((boot hn u)[i.val]?.join)) := by
  funext i c
  rw [bank, ← localWord_eq]
  exact word_eq _ _ (fun k _ => bit_eq hn u ha i c k)

theorem padding (ha : ok u = true) {i : Fin (pad P)} (hi : base u P ≤ i.val) :
    bank hn u i = fun _ => 0 := by
  rw [base_end hn ha] at hi
  funext c
  rw [bank_eq hn u ha]
  change packCell P (rounded P (boot hn u)[i.val]?.join) c = 0
  rw [← localWord_eq, List.getElem?_eq_none hi]
  exact localWord_none _ _

theorem empty (u : Data m 0 (a+1)) : bank hn u = fun _ _ => 0 := by
  funext i c
  apply word_eq
  intro k _
  simp [bit, select, orBits]

#print axioms boot_bound
#print axioms cover
#print axioms unique_slot
#print axioms select_eq
#print axioms bit_eq
#print axioms bank_eq
#print axioms padding
#print axioms empty

end CCV.MixedSchedule.Boot
