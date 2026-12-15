import CCV.Picks.Description
import CCV.Picks.Draft
import CCV.Picks.Fair
import CCV.Picks.Rank

namespace CCV.Picks

open CCV.Model

variable {m n : Nat}

/-- The store is computed by the checked machine, without a serial allocation oracle. -/
def execute (r : Fin m → Ranking m) : Store Bool :=
  (bRun (inputs m) (program r)).get (by obtain ⟨s, hs⟩ := program_runs r; simp [hs])

theorem execute_eq (r : Fin m → Ranking m) : bRun (inputs m) (program r) = some (execute r) :=
  (Option.some_get _).symm

theorem description_runs (r : Fin m → Ranking m) :
    (Encoding.decodeBits (fieldWidth m) (m + m + m * m) (description r)).bind
      (bRun (inputs m)) = some (execute r) := by
  rw [description_decode]
  exact execute_eq r

def picks (r : Fin m → Ranking m) : Fin m → Fin m := decode r (execute r)

theorem picks_eq_draft (r : Fin m → Ranking m) : picks r = draft r :=
  decode_eq (execute_eq r) (draft_spec r)

theorem picks_spec (r : Fin m → Ranking m) : Draft r (picks r) :=
  (picks_eq_draft r).symm ▸ draft_spec r

theorem observed (r : Fin m → Ranking m) (t g : Fin m) :
    seen r (execute r) t g = true ↔ g = picks r t :=
  seen_iff (execute_eq r) (picks_spec r) t g

theorem observed_iff_first (r : Fin m → Ranking m) (t g : Fin m) :
    seen r (execute r) t g = true ↔ First (r t) (Taken (picks r) t) g := by
  rw [observed]
  constructor
  · rintro rfl
    exact picks_spec r t
  · intro hf
    obtain ⟨hl, hr⟩ := start_turn (picks_spec r) t
    have hs := (r t).split ((r t).index g)
    have hx := (row_hit_iff hl hr hf hs).mpr ((r t).item_index g)
    exact ((r t).item_index g).symm.trans ((row_hit_iff hl hr (picks_spec r t) hs).mp hx)

/-- Both sides of the row invariant, read directly from the terminal archive. -/
theorem archive_boundary (r : Fin m → Ranking m) (k : Nat) (hk : k ≤ m) :
    (∀ u, (execute r).out (slot r (k * m) (left u)) = some true ↔ k ≤ u.val) ∧
    (∀ g, (execute r).out (slot r (k * m) (right g)) = some true ↔
      ∃ u : Fin m, u.val < k ∧ picks r u = g) := by
  simp only [read_slot (execute_eq r), wires_boundary r k hk, Option.some.injEq]
  exact boundary_spec (picks_spec r) k hk

/-- Arbitrary strict lists, even if they vary from turn to turn. -/
theorem strict_rankings (r : Fin m → Ranking m) :
    bRun (inputs m) (program r) = some (execute r) ∧
    (program r).length = m + m + m * m ∧ (program r).countP BGate.isCmp = m * m ∧
    ((program r).flatMap BGate.refs).Nodup ∧
    (∀ t g, seen r (execute r) t g = true ↔ g = picks r t) ∧
    Draft r (picks r) ∧ Function.Injective (picks r) ∧ ∀ g, ∃ t, picks r t = g :=
  ⟨execute_eq r, (program_stats r).1, (program_stats r).2, program_linear r,
    observed r, picks_spec r, (picks_spec r).bijective⟩

def allocation (n : Nat) (r : Fin m → Ranking m) : Nat → List (Fin m) := bundle n (picks r)

theorem allocation_mem (hn : 0 < n) (r : Fin m → Ranking m) (i : Nat) (g : Fin m) :
    g ∈ allocation n r i ↔ ∃ t : Fin m, t.val % n = i ∧ seen r (execute r) t g = true := by
  simp only [allocation, mem_bundle_iff hn, observed, eq_comm (a := g)]

theorem allocation_valid (hn : 0 < n) (r : Fin m → Ranking m) :
    IsAllocation n (allocation n r) :=
  bundle_isAllocation hn (picks r) (picks_spec r).bijective

/-- Existing preference tables may use any tie-break consistent with the values. -/
theorem compatible_ef1 (hn : 0 < n) (v : Nat → Fin m → Nat) (r : Fin m → Ranking m)
    (ho : ∀ t, (r t).goods.Pairwise (fun a b => v (t.val % n) b ≤ v (t.val % n) a)) :
    EF1 n v (allocation n r) :=
  roundRobin_ef1 hn v (picks r) ((picks_spec r).dominates (fun t => v (t.val % n)) ho)

/-- In particular no preference or optimality hypothesis is required on a value table. -/
theorem roundRobin (hn : 0 < n) (v : Nat → Fin m → Nat) :
    let r := byValue n v
    bRun (inputs m) (program r) = some (execute r) ∧
    (program r).countP BGate.isCmp = m * m ∧ ((program r).flatMap BGate.refs).Nodup ∧
    (∀ t g, seen r (execute r) t g = true ↔ First (r t) (Taken (picks r) t) g) ∧
    IsAllocation n (allocation n r) ∧ EF1 n v (allocation n r) := by
  let r := byValue n v
  exact ⟨execute_eq r, (program_stats r).2, program_linear r, observed_iff_first r,
    allocation_valid hn r, compatible_ef1 hn v r (byValue_order n v)⟩

#print axioms description_runs
#print axioms picks_eq_draft
#print axioms observed_iff_first
#print axioms archive_boundary
#print axioms strict_rankings
#print axioms allocation_mem
#print axioms allocation_valid
#print axioms compatible_ef1
#print axioms roundRobin

end CCV.Picks
