import CCV.MixedBoot.TotalGraph

namespace CCV.MixedBoot

open Sharing Words MixedSchedule
open MixedInput (inputs)
open Encoding.Extra.Mixed (Data)
open Replay (Gen sizeBits Implements)

variable {m P a s w : Nat} (hn : 3 ≤ a+1) {g : Gen} {params : List Bool}

theorem realizes_iff (m P : Nat) :
    let T := inputs m P (a+1)
    g.Realizes params (graph hn m P) w s ↔
      InputRuns g params w s T ∧ BankRuns hn g params w s m P id T := by
  intro T
  exact (fromInputs_realizes_iff (g := g) (params := params) (w := w) (space := s)
    (p := bankB hn m P id) (graph_spec hn m P []).1).trans
      (and_congr_right fun _ => bank_runs_iff hn m P id T)

namespace Total

private theorem batch_iff {α : Type} {n cost : Nat} {p : Fin n → Build α}
    (z : Nat) (empty : α) (h : ∀ k : Fin n, (p k (z+k.val*cost)).size = cost) :
    PackRuns g params w s z (batch cost empty p z) ↔
      ∀ k : Fin n, PackRuns g params w s (z+k.val*cost) (p k (z+k.val*cost)) := by
  let f (k : Nat) := if hk : k < n then p ⟨k,hk⟩ else pureB empty
  have ht (k : Nat) (hk : k < n) : (f k (z+k*cost)).size = cost := by
    rw [show f k = p ⟨k,hk⟩ from dite_eq_left hk]
    exact h _
  rw [batch, PackRuns.par_iff (p := f) ht]
  constructor
  · intro h k
    simpa only [f, dite_eq_left k.isLt] using h k k.isLt
  · intro h k hk
    unfold f
    rw [dite_eq_left hk]
    exact h ⟨k,hk⟩

def poolRoots (m P N z k : Nat) : Bus :=
  if k < P*17*N then laneRoot (shortWidth P N) (width P N) (Boot.fieldDepth m P N)
    (z+k*stride m P N) else id

theorem pool_out (m P : Nat) (src : Bus) (z : Nat) :
    (poolB hn m P src z).out = poolRoots m P (a+1) z := by
  funext k j
  simp only [poolB, batch, parB, poolRoots]
  split
  · exact lane_root _ _ _ _ _ _ _ _ _
  · rfl

def PoolRuns (g : Gen) (params : List Bool) (w s m P : Nat) (src : Bus) (z : Nat) :=
  ∀ k : Fin (P*17*(a+1)),
    let q := MixedSchedule.splitAt (u := P*17) (v := a+1) k
    let r := MixedSchedule.splitAt (u := P) (v := 17) q.1
    LaneRuns g params w s (shortWidth P (a+1)) (width P (a+1)) (bits P (a+1))
      (Boot.fieldDepth m P (a+1)) src (top hn m r.1 r.2 q.2) (bot hn m r.1 r.2 q.2)
      (z+k.val*stride m P (a+1))

theorem pool_runs_iff (m P : Nat) (src : Bus) (z : Nat) :
    PackRuns g params w s z (poolB hn m P src z) ↔ PoolRuns hn g params w s m P src z := by
  unfold poolB
  rw [batch_iff z id (p := blockB hn (P := P) m src) (cost := stride m P (a+1))
    (fun _ => lane_size _ _ _ _ _ _ _ _)]
  simp only [PoolRuns, blockB, candidateB, lane_runs_iff]

def PickRuns (g : Gen) (params : List Bool) (w s m P N : Nat) (src : Bus)
    (out : Nat → Bus) (z : Nat) :=
  ∀ k : Fin (coords P N * width P N),
    let r := MixedSchedule.splitAt (u := coords P N) (v := width P N) k
    let q := MixedSchedule.splitAt (u := pad P) (v := N) r.1
    let h := Boot.fieldDepth m P N
    let base := z+k.val*slots h
    ∀ j, j < slots h → GateRuns g params w s (base+j)
      (slot (wires m P N src out q.2 r.2) h (selector m N q.1) base j)

theorem pick_runs_iff (m P N : Nat) (src : Bus) (out : Nat → Bus) (z : Nat) :
    PackRuns g params w s z (gatherB m P N src out z) ↔ PickRuns g params w s m P N src out z :=
  batch_iff z 0 (p := pickB m P N src out) (cost := slots (Boot.fieldDepth m P N)) (fun _ => rfl)

def BankRuns (g : Gen) (params : List Bool) (w s m P : Nat) (src : Bus) (z : Nat) :=
  if P = 0 then GateRuns g params w s z (.lit false) else
    PoolRuns hn g params w s m P src z ∧
    PickRuns g params w s m P (a+1) src (poolRoots m P (a+1) z) (z+poolN m P (a+1))

theorem bank_runs_iff (m P : Nat) (src : Bus) (z : Nat) :
    PackRuns g params w s z (bankB hn m P src z) ↔ BankRuns hn g params w s m P src z := by
  rw [bankB, BankRuns]
  split
  next hp => rw [MixedBoot.bank_array_iff, ite_eq_left hp]
  next =>
    rw [PackRuns.seq_iff, pool_runs_iff, pool_out, pick_runs_iff]
    rfl

theorem realizes_iff (m P : Nat) :
    let T := inputs m P (a+1)
    g.Realizes params (graph hn m P) w s ↔
      InputRuns g params w s T ∧ BankRuns hn g params w s m P id T := by
  intro T
  have hs := (compiled hn (m := m) (P := P) ⟨fun _ => false⟩).1
  exact (fromInputs_realizes_iff (g := g) (params := params) (w := w) (space := s)
    (p := bankB hn m P id) hs).trans (and_congr_right fun _ => bank_runs_iff hn m P id T)

/-- One address constant works for all dimensions. The remaining requirement
    is execution by the same machine on the very same parameter tape. -/
theorem interface : ∃ e, ∀ m P a (hn : 3 ≤ a+1) (g : Gen) (params : List Bool) (s : Nat),
    let T := inputs m P (a+1)
    let W := e*sizeBits T
    Implements g params (graph hn m P) W s ↔
      InputRuns g params W s T ∧ BankRuns hn g params W s m P id T := by
  obtain ⟨e,he⟩ := polynomial
  refine ⟨e, ?_⟩
  intro m P a hn g params s T W
  have h : T + gates m P (a+1) ≤ 2^W := Nat.le_trans (he m P _) (Replay.polynomial_fit _ _)
  refine Iff.trans ?_ (realizes_iff hn m P)
  exact ⟨fun h => h.generator, fun hg => ⟨(graph_size hn m P).symm ▸ h,
    Nat.le_trans (Nat.le_add_right T _) h, hg⟩⟩

theorem replay_bit (hg : Implements g params (graph hn m P) w s) (b : Data m P (a+1))
    (k : Fin (coords P (a+1) * width P (a+1))) :
    let xs := List.ofFn b.bits
    let addr := Replay.word w (pins m P (a+1) k)
    let start := Replay.initial g addr
    let limit := 4*((depthConst+101)*sizeBits (inputs m P (a+1))^3)+(w+s)
    ∃ t, Replay.Run.iter (Replay.step params xs) start t =
        some (Replay.final g addr (send (Boot.bank hn b) k)) ∧
      Replay.Run.peak (Replay.step params xs) Replay.cost start t ≤ limit ∧
      Replay.workBits params xs start t ≤ 9*limit+16 := by
  have hk := (compiled hn b).2.2 k
  have he : (graph hn m P).eval (List.ofFn b.bits) (pins m P (a+1) k) =
      send (Boot.bank hn b) k := hk.eval
  rw [← he]
  exact hg.bounded _ hk.lt (Nat.le_trans hk.depth (cubic _ _ _))

#print axioms MixedBoot.realizes_iff
#print axioms pool_out
#print axioms pool_runs_iff
#print axioms pick_runs_iff
#print axioms bank_runs_iff
#print axioms realizes_iff
#print axioms interface
#print axioms replay_bit

end Total
end CCV.MixedBoot
