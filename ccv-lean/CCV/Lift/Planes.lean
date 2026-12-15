import CCV.Lift.PlaneNet
import CCV.Lift.PlaneSlots
import CCV.Lift.Mixed
import CCV.Lift.Signature
import CCV.Model.Counts

namespace CCV.Lift.Mixed

open CCV.Model

variable {N : Nat} {V : Type} {A : Ops N V} {R : V} {x : Nat → Bool}
  {gs : List (Gate N)} {s : Store (Val N)} {d : Store (Ticket N V)}

theorem history (l : Laws A R) (h : run x gs = some s) :
    ∃ d, Certified (mixed N x) (emit x) (alg A R) (Cert A R) (Step A x) gs s d ∧
      Evolution (SlotStep A) (gs.map fee) (A.collect (History.active d))
        (A.collect (History.saved d)) := by
  obtain ⟨d, hd⟩ := certify (run_iff_trace.mp h) (template N x) (local_rule x l)
  exact ⟨d, hd, slots l.slots hd.history⟩

theorem all_ports (l : Laws A R) (h : run x gs = some s) :
    ∃ d, History Gate.refs (Step A x) gs d ∧ d.used = s.used ∧
      ∀ p u, s.out p = some u → ∃ i a c,
        (net x gs).ports.out p = some i ∧ i < (net x gs).rows.length ∧
        read (alg A R) (net x gs).rows i = some a ∧ d.out p = some c ∧
        (A.slots c).length = u.slots ∧ Cert A R u a c := by
  obtain ⟨d, hd, _⟩ := history l h
  refine ⟨d, hd.history, hd.history.used.trans hd.compiled.trace.used.symm, ?_⟩
  intro p u hp
  obtain ⟨i, a, c, hi, hb, hv, ht, _, pr⟩ := hd.all_ports p u hp
  refine ⟨i, a, c, hi, hb, hv, ht, ?_, pr⟩
  rw [Ops.slots_length, pr.tag]
  cases u <;> rfl

/-- Counts are taken in the actual chronological list, with one slot per
Boolean and two per plane, including entries already consumed. -/
theorem archive_count
    (h : Certified (mixed N x) (emit x) (alg A R) (Cert A R) (Step A x) gs s d) :
    (A.collect (History.saved d)).length = s.archive Val.slots ∧
      (A.collect (History.saved d)).length ≤ 4 * gs.length := by
  have eq (ps : List Nat) : (A.collect (ps.filterMap d.out)).length = s.total Val.slots ps := by
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      cases hp : s.out p with
      | none => simp [Store.total, Ops.collect] at ih; simp [Ops.collect, Store.total,
          (h.vacant hp).2.2, hp, weight, ih]
      | some u =>
        obtain ⟨_, _, c, _, _, _, ht, _, pr⟩ := h.all_ports p u hp
        have len : (A.slots c).length = u.slots := by
          rw [Ops.slots_length, pr.tag]; cases u <;> rfl
        unfold Ops.collect Store.total at ih ⊢
        simp [ht, hp, weight, len, ih]
  have t := h.history.time.trans h.compiled.trace.time.symm
  rw [History.saved, t, eq]
  exact ⟨rfl, (run_counts (run_iff_trace.mpr h.compiled.trace)).2.2.2.2.2⟩

/-- Only the static type, the address table, and the observed row enter
the readout. In particular, no semantic tags are read from the tickets. -/
def observe (A : Ops N V) [DecidableRel A.le] (x : Nat → Bool) (gs : List (Gate N))
    (obs : Nat → Option V) (p : Nat) : Option (Val N) := do
  let k ← (kindsOf gs).out p
  let i ← (net x gs).ports.out p
  let y ← obs i
  return decode A k y

theorem readout [DecidableRel A.le] (l : Laws A R) (angles : Angles A)
    (h : run x gs = some s) {n : Nat} (cap : gs.length ≤ n)
    (good : V → Prop) (peak : Peak (SlotStep A) n good) (near : V → V → Prop)
    (signal : ∀ u a c y, Cert A R u a c → (∀ t ∈ A.slots c, good t) → near a y →
      Close A u (A.bounded y))
    (obs : Nat → Option V)
    (accuracy : ∀ i a, read (alg A R) (net x gs).rows i = some a →
      ∃ y, obs i = some y ∧ near a y) : observe A x gs obs = s.out := by
  obtain ⟨d, hd, _⟩ := history l h
  have bound := slot_bound l.slots hd.history cap peak
  funext p
  rw [observe, static_kinds h]
  cases hp : s.out p with
  | none => rfl
  | some u =>
    obtain ⟨i, a, c, hi, _, hv, _, hc, pr⟩ := hd.all_ports p u hp
    obtain ⟨y, hy, ha⟩ := accuracy i a hv
    have close := signal u a c y pr (bound c hc) ha
    have hn : 0 < N := Nat.lt_of_lt_of_le (by decide : 0 < 3) l.atoms
    have eq := decode_correct l.toOrderLaws angles hn close
    change (net x gs).ports.out p = some i at hi
    simp [hi, hy, eq]

#print axioms history
#print axioms all_ports
#print axioms archive_count
#print axioms readout

end CCV.Lift.Mixed
