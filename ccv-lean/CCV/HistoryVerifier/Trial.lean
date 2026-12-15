import CCV.HistoryVerifier.Static

namespace CCV.HistoryVerifier.Instance
open Replay Schedule Prog Verify

variable (e : Instance)

/-- Independent supply promise. Only runs of the original fixed generator,
    the network semantics, the address format and true rows are used. -/
def Good (legal : Semantics) (y : List Bool) : Prop :=
  ∃ (data : e.Data) (tab : e.Table) (out : Archive),
    (∀ i, e.sends y (e.netAddr i) (data i)) ∧ legal (tape data) out ∧
    ∀ t, t ≤ e.T →
      (∀ j k, e.sends y (e.rowAddr t j k) (tab t j k)) ∧
      stateNo (tab t) < e.M.states ∧
      (∀ i, enable (tab t) i = 0 ∨ (enable (tab t) i = 1 ∧
        ∀ k, (out (address (tab t) i k)).isSome = true)) ∧
      decode (unpack (tab t) out) = trueRow e.M e.x e.T t

def Promise (legal : Semantics) : Prop := ∃ y : List Bool, y.length = e.p ∧ e.Good legal y

def entries (y : List Bool) (out : Archive) (t : Nat) := unpack (e.table y t) out

variable {e} {legal : Semantics} {y : List Bool} {flag : Bool} {out : Archive} {w : Nat}

theorem good_iff (h : ∀ a, legal (tape (e.data y)) a ↔ flag = true ∧ out = a) :
    e.Good legal y ↔ (e.allData y && flag && pass (e.entries y out) e.x e.T) = true := by
  rw [Bool.and_eq_true, Bool.and_eq_true, allData, testAll_iff, pass_iff]
  constructor
  · rintro ⟨data, tab, archive, hd, ha, hr⟩
    have ed : data = e.data y := funext fun i => ((e.sends_iff _ _ _).mp (hd i)).1
    subst data
    obtain ⟨accept, rfl⟩ := (h archive).mp ha
    have et (t) (ht : t ≤ e.T) : tab t = e.table y t :=
      funext fun j => funext fun k => ((e.sends_iff _ _ _).mp ((hr t ht).1 j k)).1
    refine ⟨⟨fun i => ((e.sends_iff _ _ _).mp (hd i)).2, accept⟩, ?_, ?_⟩
    · intro t ht
      rw [entries, ← et t ht]
      obtain ⟨a, b, c, _⟩ := hr t ht
      exact valid_iff.mpr ⟨fun j k => ((e.sends_iff _ _ _).mp (a j k)).2, b, c⟩
    · intro t ht
      rw [rows, entries, ← et t ht]
      exact (hr t ht).2.2.2
  · rintro ⟨⟨data, accept⟩, valid, eq⟩
    refine ⟨e.data y, e.table y, out, fun i => (e.sends_iff _ _ _).mpr ⟨rfl, data i⟩,
      (h out).mpr ⟨accept, rfl⟩, ?_⟩
    intro t ht
    obtain ⟨a, b, c⟩ := valid_iff.mp (valid t ht)
    exact ⟨fun j k => (e.sends_iff _ _ _).mpr ⟨rfl, a j k⟩, b, c, eq t ht⟩

variable (e)

def readRow (y : List Bool) (t : Nat) : Prog (Entry e.M e.W) :=
  load e.M e.W (fun j k => e.invoke y (e.rowAddr t j k)) (e.d.port (e.bit y))

def test (y : List Bool) : Prog Bool :=
  ((e.full y).both (e.d.ask (e.bit y) .flag)).both (verify (e.readRow y) e.x e.T)

def trial (y : List Bool) (t : Fin (e.T+1)) (q : Bit e.M e.T) : Prog (Option Bool) :=
  (e.test y).bind fun ok =>
    if ok then (query (e.readRow y) t q).bind fun a => .ret (some a) else .ret none

def portCost (w : Nat) := e.d.space e.bitCost w
def rowCost (w : Nat) := loadCost e.M e.W e.callCost (e.portCost w)
def trialCost (w : Nat) :=
  e.fullCost + e.portCost w + e.rowCost w + 8 * frame e.M e.W e.T + 10

variable {e}

theorem readRow_run (hy : y.length = e.p)
    (hp : ∀ j, (e.d.port (e.bit y) j).Runs (e.portCost w) (out j)) :
    Reads (e.readRow y) (e.entries y out) e.T (e.rowCost w) := by
  intro t _
  exact load_run (fun j k => invoke_run hy (Nat.le_of_eq (e.row_len t j k))) hp

/-- Total even for a candidate on which the supplier is partial. The
    first two checks rule out a failed bit and an illegal network before
    the result of any history check can be used. -/
theorem trial_run (hd : e.d.Implements legal w) (hy : y.length = e.p)
    (t : Fin (e.T+1)) (q : Bit e.M e.T) :
    ∃ v, (e.trial y t q).Runs (e.trialCost w) v ∧
      (e.Good legal y ↔ v = some (truth e.x t q)) ∧ (¬e.Good legal y ↔ v = none) := by
  obtain ⟨flag, out, hf, hp, h⟩ := Device.reads hd (xs := tape (e.data y))
    (by simp [tape]) (bit_run hy)
  have hr := readRow_run (w := w) hy hp
  have testRun := ((full_run hy).both hf).both (verify_run hr e.x)
  have iffGood := good_iff h
  let R := e.rowCost w + 4 * frame e.M e.W e.T
  let C := max R 3
  have bound : max (max (max e.fullCost (e.portCost w) + 3)
      (e.rowCost w + 8*frame e.M e.W e.T) + 3) (1+C) ≤ e.trialCost w := by
    unfold trialCost C R; omega
  unfold trial test
  cases he : (e.allData y && flag && pass (e.entries y out) e.x e.T) with
  | false =>
    rw [he] at testRun iffGood
    refine ⟨none, Runs.mono ?_ bound, by simp [iffGood], by simp [iffGood]⟩
    refine Runs.bind (c := C) testRun ?_
    exact (ret_run _).mono (Nat.le_trans (by decide : width (Option Bool) ≤ 3) (Nat.le_max_right ..))
  | true =>
    have ok := he
    rw [Bool.and_eq_true] at ok
    have qr := query_run hr t q
    rw [result_eq ok.2] at qr
    rw [he] at testRun iffGood
    refine ⟨some (truth e.x t q), Runs.mono ?_ bound, by simp [iffGood], by simp [iffGood]⟩
    refine Runs.bind (c := C) testRun ?_
    simp only [ite_true]
    refine Runs.bind (c := 2) qr ?_
    exact ret_run _

#print axioms good_iff
#print axioms readRow_run
#print axioms trial_run

end CCV.HistoryVerifier.Instance
