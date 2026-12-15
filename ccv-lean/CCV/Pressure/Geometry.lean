import CCV.Pressure.Grid

namespace CCV.Pressure

variable {k i j a b u v : Nat}

/-- Each phase uses all its `2*k` noncentral lanes. The extra central
wire, numbered `2*d`, never has to be chosen for a comparison. -/
theorem lane_covers (hi : i < 2*k) : ∃ s j, j < k ∧ lane k s j = i := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : i < 2*k
    · obtain ⟨s,j,hj,he⟩ := ih h
      refine ⟨!s,k-1-j+1,by omega,?_⟩
      rw [lane, Bool.not_not, show k-1-(k-1-j) = j by omega, he]
    · by_cases e : i = 2*k
      · exact ⟨false,0,by omega,by simp [lane,e]⟩
      · exact ⟨true,0,by omega,by simp [lane]; omega⟩

theorem line_entry (k a : Nat) (hj : j < b) :
    (line k a b)[j]? = some (col k j, row k a) := by
  induction b with
  | zero => omega
  | succ b ih =>
    rw [line]
    by_cases e : j < b
    · rw [List.getElem?_append_left (by simpa using e), ih e]
    · rw [List.getElem?_append_right (by simp; omega), show j = b by omega]
      simp

theorem square_entry (hi : i < a) (hj : j < k) :
    (square k a)[i*k+j]? = some (col k j, row k i) := by
  induction a with
  | zero => omega
  | succ a ih =>
    rw [square]
    by_cases e : i < a
    · have h := Nat.mul_le_mul_right k e
      rw [Nat.succ_mul] at h
      rw [List.getElem?_append_left (by simp; omega), ih e]
    · rw [List.getElem?_append_right (by simp; have := Nat.mul_le_mul_right k (show a ≤ i by omega); omega),
        show i = a by omega, square_length, Nat.add_sub_cancel_left, line_entry _ _ hj]

def radius (k j : Nat) := min j (2*k-2-j)

/-- Cell `(a,b)` belongs to layer `a+b` at station `a-b`. This recovers
exactly the parity-restricted interval of the diamond. -/
theorem layer_stations (hk : 0 < k) (j : Nat) (z : Int) :
    (∃ a b : Nat, a < k ∧ b < k ∧ j = a+b ∧ z = (a : Int)-b) ↔
    j ≤ 2*k-2 ∧ ∃ l : Nat, l ≤ radius k j ∧ z = 2*(l : Int) - (radius k j : Int) := by
  unfold radius
  by_cases h : j < k
  · rw [Nat.min_eq_left (by omega)]
    constructor
    · rintro ⟨a,b,ha,hb,hj,hz⟩
      exact ⟨by omega,a,by omega,by omega⟩
    · rintro ⟨hj,l,hl,hz⟩
      exact ⟨l,j-l,by omega,by omega,by omega,by omega⟩
  · rw [Nat.min_eq_right (by omega)]
    constructor
    · rintro ⟨a,b,ha,hb,hj,hz⟩
      exact ⟨by omega,k-1-b,by omega,by omega⟩
    · rintro ⟨hj,l,hl,hz⟩
      exact ⟨j-(k-1-l),k-1-l,by omega,by omega,by omega,by omega⟩

def Share (k a b u v : Nat) : Prop := col k b = col k v ∨ col k b = row k u ∨
  row k a = col k v ∨ row k a = row k u

private theorem share_iff (ha : a < k) (hb : b < k) (hu : u < k) (hv : v < k) :
    Share k a b u v ↔ a = u ∨ b = v := by
  constructor
  · rintro (h | h | h | h)
    · exact .inr (lane_unique hb hv h).2
    · exact False.elim (col_ne_row hb hu h)
    · exact False.elim (col_ne_row hv ha h.symm)
    · exact .inl (lane_unique ha hu h).2
  · rintro (rfl | rfl) <;> simp [Share]

theorem layer_disjoint (ha : a < k) (hb : b < k) (hu : u < k) (hv : v < k)
    (layer : a+b = u+v) (sep : (a,b) ≠ (u,v)) : ¬ Share k a b u v := by
  rw [share_iff ha hb hu hv]
  simp only [ne_eq, Prod.mk.injEq] at sep
  omega

/-- In the serialized list no wire has a dependency on a later layer. -/
theorem layer_order (ha : a < k) (hb : b < k) (hu : u < k) (hv : v < k)
    (before : a*k+b < u*k+v) (share : Share k a b u v) : a+b < u+v := by
  rcases (share_iff ha hb hu hv).mp share with rfl | rfl
  · omega
  · by_cases h : u ≤ a
    · have := Nat.mul_le_mul_right k h; omega
    omega

open Lean.Grind
attribute [local instance] Semiring.natCast

variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K]
  [OrderedRing K] {R : K} {g : Ops K} {d : Nat}

theorem terminal_bound (tr : Transport R g) (hr : 0 < R) (hd : 0 < d) :
    run g (fun _ => R) (phases d) (output d) ≤
      R / 2^d + (6 - (4 * NatCast.natCast d + 6) / 2^d) / R := by
  have h := phases_bound hr tr d 0 hd
  rw [Nat.sub_zero] at h
  have p := two_pow_pos (K := K) d
  apply (cancel_le p).mp
  rw [CommSemiring.mul_comm _ ((2 : K)^d)]
  apply Std.le_trans h
  apply Std.le_of_eq
  rw [budget_closed]
  grind

#print axioms lane_covers
#print axioms square_entry
#print axioms layer_stations
#print axioms layer_disjoint
#print axioms layer_order
#print axioms terminal_bound

end CCV.Pressure
