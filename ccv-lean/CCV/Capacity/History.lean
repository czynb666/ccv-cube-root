import CCV.Capacity.Transport
import CCV.Prefix.Evolution

namespace CCV.Capacity

open CCV.Lift CCV.Prefix

variable {m n M : Nat} {xs ys now past : List Rat} {as : List Nat} {fees : List Bool}

def Small (xs : List Rat) := ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 2

def Replacement (xs zs : List Rat) :=
  0 < xs.length ∧ xs.length ≤ 4 ∧ ∃ ys, Products xs ys ∧ Paid ys zs

abbrev SlotMove := Move Small Replacement

private theorem small_cover (hM : 0 < M) (h : Small xs) :
    Cover M xs (List.replicate xs.length 0) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    rw [List.length_cons, List.replicate_succ]
    obtain ⟨lo,hi⟩ := h x (.head _)
    exact .cons lo (Rat.le_trans hi (cap_start hM)) (ih (fun _ hy => h _ (List.mem_cons_of_mem _ hy)))

theorem realize {b : Bool} (hM : 8 ≤ M) (h : SlotMove b xs ys) (cov : Cover M xs as) :
    ∃ ds, Action M b as ds ∧ Cover M ys ds := by
  cases h with
  | source h =>
    cases cov
    exact ⟨_, .free (fun i => by simp [top_replicate_zero]), small_cover (by omega) h⟩
  | discard => exact ⟨[], .free (fun _ => by simp), .nil⟩
  | perm p =>
    obtain ⟨ds, perm, covered⟩ := cov.permute p.symm
    exact ⟨ds, .free (fun i => Nat.le_of_eq (top_perm perm.symm i)), covered⟩
  | pay h =>
    obtain ⟨lo,hi,_,move,paid⟩ := h
    obtain ⟨cs,ds,perm,charge,covered⟩ := rational_charge hM cov lo hi move paid
    exact ⟨ds,.paid perm charge,covered⟩

/-- The address-free process is transported with the very same comparison
count. Both the live list and the chronological archive carry certificates. -/
theorem rational_history (hM : 8 ≤ M) (e : Evolution SlotMove fees now past) :
    ∃ live log, Trace M (fees.countP id) live log ∧ Cover M now live ∧ Cover M past log := by
  induction e with
  | empty => exact ⟨[],[],.start,.nil,.nil⟩
  | @snoc gs b before past xs rest ys after _ take step put ih =>
    obtain ⟨live, log, tr, cov, old⟩ := ih
    obtain ⟨_, p, q⟩ := cov.permute take
    obtain ⟨as,U,rfl,sel,keep⟩ := q.split
    obtain ⟨ds,act,fresh⟩ := realize hM step sel
    obtain ⟨out, r, endCov⟩ := (keep.append fresh).permute put.symm
    refine ⟨out,log ++ ds,?_,endCov,old.append fresh⟩
    rw [List.countP_append]
    exact tr.step p act r.symm

theorem zero_peak : Peak SlotMove 0 (fun x => x ≤ 2) := by
  intro fees now past e hn x hx
  have bounds := Move.invariant e (fun k y => k = 0 → y ≤ 2)
    (fun hab h hz => h (by omega)) (fun h y hy _ => (h y hy).2)
    (fun _ _ _ _ hz => by contradiction)
  exact bounds x (List.mem_append_right _ hx) (by omega)

/-- Strict historical readout for arbitrary rational slot updates of arity
one through four. No bound on active list length or number of free moves. -/
theorem rational_peak (hm : 0 < m) (hnm : n ≤ m^3) :
    Peak SlotMove n (fun x => (2 : Rat)^18 * x < (9/8 : Rat)^(4096*m)) := by
  intro fees now past e hn x hx
  by_cases hz : n = 0
  · subst n; exact readout_zero hm (zero_peak _ _ _ e hn x hx)
  have hpos := Nat.pos_of_ne_zero hz
  let M := 4096*n^3
  have hM : 8 ≤ M := by have := Nat.pow_pos (n := 3) hpos; unfold M; omega
  obtain ⟨live,log,tr,_,cov⟩ := rational_history hM e
  obtain ⟨a,ha,hx'⟩ := cov.mem hx
  exact tr.readout hn rfl hm hpos hnm (List.mem_append_right _ ha) hx'

#print axioms realize
#print axioms rational_history
#print axioms zero_peak
#print axioms rational_peak

end CCV.Capacity
