import CCV.Model.Balance
import CCV.Model.Semantics

namespace CCV.Model

variable {N : Nat} {α γ : Type}

def Store.portCount (s : Store α) : Nat := s.archive (fun _ => 1)
def Store.liveCount (s : Store α) : Nat := s.liveWeight (fun _ => 1)

theorem Store.total_count {s : Store α} {ps : List Nat}
    (h : ∀ p ∈ ps, ∃ a, s.out p = some a) : s.total (fun _ => 1) ps = ps.length := by
  unfold total
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨a, ha⟩ := h p (by simp)
    have h' := ih (fun q hq => h q (by simp [hq]))
    simp [ha, weight] at h' ⊢
    omega

theorem Store.Valid.count {s : Store α} (hs : s.Valid) :
    s.liveCount + s.used.length = s.portCount := by
  have h := hs.partition (fun _ => 1)
  rwa [total_count hs.usedOut] at h

theorem Kernel.Trace.counts {K : Kernel γ α} {gs s} (h : K.Trace gs s) :
    s.liveCount + (gs.flatMap K.refs).length = s.portCount ∧
    s.portCount ≤ 2 * gs.length := by
  refine ⟨by rw [← h.used]; exact h.valid.count, ?_⟩
  induction h with
  | empty => exact Nat.le_refl _
  | @snoc gs u g z _ _ ih =>
    unfold Store.portCount at *
    rw [Store.push_archive, List.length_append, List.length_singleton]
    have hb : outputsWeight (fun _ => 1) z ≤ 2 := by
      rcases z with ⟨_ | a, _ | b⟩ <;> simp [outputsWeight, weight]
    omega

def BGate.isLoad : BGate → Bool
  | .input _ | .const _ => true
  | _ => false

def BGate.isDrop : BGate → Bool
  | .drop _ => true
  | _ => false

theorem BGate.port_balance {g : BGate} {x v z} (h : g.eval x v = some z) :
    outputsWeight (fun _ => 1) z + g.isDrop.toNat = g.refs.length + g.isLoad.toNat := by
  cases g
  case' drop p | copy p | neg p => cases hp : v p
  case' cmp p q => cases hp : v p <;> cases hq : v q
  all_goals simp [eval, *] at h
  all_goals subst z; rfl

theorem bRun_counts {x gs s} (h : bRun x gs = some s) :
    s.liveCount + gs.countP BGate.isDrop = gs.countP BGate.isLoad ∧
    s.liveCount + (gs.flatMap BGate.refs).length = s.portCount ∧
    s.portCount ≤ 2 * gs.length ∧ gs.countP BGate.isCmp ≤ gs.length := by
  have tr := bRun_iff_trace.mp h
  refine ⟨?_, tr.counts.1, tr.counts.2, List.countP_le_length⟩
  clear h
  induction tr with
  | empty => rfl
  | @snoc pre u g z _ e ih =>
    have b := e.balance (fun _ => 1)
    rw [Store.total_count (fun p hp => (e.live p hp).1)] at b
    have c := BGate.port_balance (g := g) (x := x) (v := u.out) e.result
    change (_ + g.refs.length = _) at b
    unfold Store.liveCount at *
    rw [List.countP_append, List.countP_append]
    cases hd : g.isDrop <;> cases hl : g.isLoad <;>
      simp [hd, hl] at c ⊢ <;> omega

def Val.slots : Val N → Nat
  | .bit _ => 1
  | .plane _ => 2

def Gate.newSlots : Gate N → Nat
  | .input _ | .const _ => 1
  | .load _ => 2
  | _ => 0

def Gate.dropped (g : Gate N) (v : Nat → Option (Val N)) : Nat :=
  match g with
  | .drop p => weight Val.slots (v p)
  | _ => 0

/-- All updates other than loads and discards conserve slot count. In particular
pack and split need no assumption about the eventual readout direction. -/
theorem Gate.slot_balance {g : Gate N} {x} {s : Store (Val N)} {z}
    (h : g.eval x s.out = some z) :
    outputsWeight Val.slots z + g.dropped s.out = s.total Val.slots g.refs + g.newSlots ∧
    s.total Val.slots g.refs ≤ 4 ∧ outputsWeight Val.slots z ≤ 4 := by
  cases g
  case' drop p | copy p | neg p | dual p | split _ p =>
    rcases hp : s.out p with _ | (b | u)
  case' perm f p =>
    by_cases hf : ((List.finRange N).map f).Nodup <;> rcases hp : s.out p with _ | (b | u)
  case' cmp p q | meetJoin p q =>
    rcases hp : s.out p with _ | (b | u) <;> rcases hq : s.out q with _ | (c | v)
  case' pack i j p q =>
    by_cases hij : i = j <;> rcases hp : s.out p with _ | (b | u) <;>
      rcases hq : s.out q with _ | (c | v)
  all_goals simp [eval, *] at h
  all_goals subst z; simp [outputsWeight, Store.total, weight, Val.slots, newSlots, dropped, refs, *]

theorem mixed_balance {x} {s : Store (Val N)} {g z} (e : (mixed N x).Event s g z) :
    (s.push g.refs z).liveWeight Val.slots + g.dropped s.out =
      s.liveWeight Val.slots + g.newSlots := by
  have b := e.balance Val.slots
  have c := (Gate.slot_balance (g := g) (x := x) (s := s) e.result).1
  change (s.push g.refs z).liveWeight Val.slots + s.total Val.slots g.refs = _ at b
  omega

theorem run_counts {x} {gs : List (Gate N)} {s} (h : run x gs = some s) :
    s.liveCount + (gs.flatMap Gate.refs).length = s.portCount ∧
    s.portCount ≤ 2 * gs.length ∧ gs.countP Gate.isCmp ≤ gs.length ∧
    s.liveWeight Val.slots ≤ (gs.map Gate.newSlots).sum ∧
    (gs.map Gate.newSlots).sum ≤ 2 * gs.length ∧ s.archive Val.slots ≤ 4 * gs.length := by
  have tr := run_iff_trace.mp h
  refine ⟨tr.counts.1, tr.counts.2, List.countP_le_length, ?_⟩
  clear h
  induction tr with
  | empty => exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
  | @snoc pre u g z _ e ih =>
    have hnew : g.newSlots ≤ 2 := by cases g <;> simp [Gate.newSlots]
    have hb := mixed_balance e
    have hcap := (Gate.slot_balance (g := g) (x := x) (s := u) e.result).2.2
    simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
      List.length_append, List.length_singleton, Store.push_archive]
    change (u.push g.refs z).liveWeight Val.slots ≤ _ ∧ _
    omega

#print axioms Kernel.Trace.counts
#print axioms bRun_counts
#print axioms Gate.slot_balance
#print axioms mixed_balance
#print axioms run_counts

end CCV.Model
