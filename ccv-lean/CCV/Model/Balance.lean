import CCV.Model.Linear

namespace CCV.Model

variable {α γ : Type}

def weight (w : α → Nat) : Option α → Nat
  | none => 0
  | some a => w a

def outputsWeight (w : α → Nat) (z : Option α × Option α) : Nat :=
  weight w z.1 + weight w z.2

def Store.total (s : Store α) (w : α → Nat) (ps : List Nat) : Nat :=
  (ps.map fun p => weight w (s.out p)).sum

def Store.archive (s : Store α) (w : α → Nat) : Nat := s.total w (List.range (2 * s.time))

/-- Count only occupied slots not yet used as inputs. -/
def Store.liveWeight (s : Store α) (w : α → Nat) : Nat :=
  ((List.range (2 * s.time)).map fun p =>
    if p ∈ s.used then 0 else weight w (s.out p)).sum

private theorem remove_one (f : Nat → Nat) {p n : Nat} (hp : p < n) :
    ((List.range n).map fun i => if i = p then 0 else f i).sum + f p =
      ((List.range n).map f).sum := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ]
    by_cases he : p = n
    · subst p
      have same : ((List.range n).map fun i => if i = n then 0 else f i) =
          (List.range n).map f := by
        apply List.map_congr_left
        intro i hi
        exact ite_eq_right (Nat.ne_of_lt (List.mem_range.mp hi))
      simp [same]
    · have h := ih (by omega)
      simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        ite_eq_right (Ne.symm he)]
      omega

private theorem split_total (f : Nat → Nat) (n : Nat) (ps : List Nat)
    (hd : ps.Nodup) (hb : ∀ p ∈ ps, p < n) :
    ((List.range n).map fun i => if i ∈ ps then 0 else f i).sum + (ps.map f).sum =
      ((List.range n).map f).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨fresh, hn⟩ := List.nodup_cons.mp hd
    have r := remove_one (fun i => if i ∈ ps then 0 else f i) (hb p (by simp))
    rw [ite_eq_right fresh] at r
    have m : (fun i => if i ∈ p :: ps then 0 else f i) =
        (fun i => if i = p then 0 else if i ∈ ps then 0 else f i) := by
      funext i
      by_cases he : i = p <;> simp [he]
    rw [m, List.map_cons, List.sum_cons, ← Nat.add_assoc, r]
    exact ih hn (fun i h => hb i (List.mem_cons_of_mem p h))

theorem Store.Valid.partition {s : Store α} (hs : s.Valid) (w : α → Nat) :
    s.liveWeight w + s.total w s.used = s.archive w := by
  apply split_total _ _ _ hs.linear
  intro p hp
  obtain ⟨a, ha⟩ := hs.usedOut p hp
  exact hs.bound p a ha

theorem Store.push_total (s : Store α) (w : α → Nat) (ps z) {qs : List Nat}
    (h : ∀ p ∈ qs, p < 2 * s.time) : (s.push ps z).total w qs = s.total w qs := by
  unfold total
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  rw [s.push_old _ _ (h p hp)]

theorem Store.push_archive (s : Store α) (w : α → Nat) (ps z) :
    (s.push ps z).archive w = s.archive w + outputsWeight w z := by
  have h := s.push_total w ps z (qs := List.range (2 * s.time)) (by simp)
  unfold total at h
  unfold archive total
  rw [push_time, show 2 * (s.time + 1) = 2 * s.time + 1 + 1 by omega,
    List.range_succ, List.range_succ]
  simp only [List.map_append, List.sum_append, h, List.map_singleton, List.sum_singleton,
    push_left, push_right, outputsWeight, Nat.add_assoc]

/-- Exact resource change, for any per-value weight. The proof uses both
disjointness and absence of repetition *inside* the current input list. -/
theorem Kernel.Event.balance {K : Kernel γ α} {s g z} (e : K.Event s g z) (w : α → Nat) :
    (s.push (K.refs g) z).liveWeight w + s.total w (K.refs g) =
      s.liveWeight w + outputsWeight w z := by
  have a := e.after.partition w
  have b := e.valid.partition w
  have old : ∀ p ∈ s.used ++ K.refs g, p < 2 * s.time := by
    intro p hp
    rcases List.mem_append.mp hp with hu | hr
    · obtain ⟨x, hx⟩ := e.valid.usedOut p hu
      exact e.valid.bound p x hx
    · exact e.earlier hr
  rw [Store.push_used, s.push_total w _ _ old, Store.push_archive] at a
  have hu : s.total w (s.used ++ K.refs g) = s.total w s.used + s.total w (K.refs g) := by
    simp [Store.total]
  omega

#print axioms Store.Valid.partition
#print axioms Kernel.Event.balance

end CCV.Model
