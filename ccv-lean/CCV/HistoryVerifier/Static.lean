import CCV.HistoryVerifier.Device
import CCV.HistoryVerifier.Verify
import CCV.HistoryVerifier.Clock

namespace CCV.HistoryVerifier
open Replay Schedule Prog

/-- Fixed controls plus the ordinary instance parameters. No advice,
    schedule, description or successful witness is part of the instance. -/
structure Instance where
  M : Machine
  gen : Gen
  d : Device
  x : List Bool
  T : Nat
  p : Nat
  U : Nat

namespace Instance
variable (e : Instance)

def W := sizeBits (e.T + e.d.L + 2*e.d.n + e.M.states)

def netAddr (i : Fin e.d.L) := false :: word e.W i.val

def rowAddr (t : Nat) (j : Fin (fields e.M)) (k : Fin e.W) :=
  true :: (word e.W t ++ word (sizeBits (fields e.M)) j.val ++ word (sizeBits e.W) k.val)

def addrLen := e.W + sizeBits (fields e.M) + sizeBits e.W + 1

theorem net_len (i : Fin e.d.L) : (e.netAddr i).length ≤ e.addrLen := by
  simp only [netAddr, List.length_cons, length_word, addrLen]; omega

theorem row_len (t j k) : (e.rowAddr t j k).length = e.addrLen := by
  simp [rowAddr, addrLen, Nat.add_assoc]

theorem fits : e.T + e.d.L + 2*e.d.n + e.M.states < 2^e.W :=
  Nat.lt_trans (Nat.lt_add_of_pos_right (by decide : 0 < 2)) Nat.lt_log2_self

theorem net_inj {i j : Fin e.d.L} (h : e.netAddr i = e.netAddr j) : i = j := by
  have := e.fits
  exact Fin.ext ((word_inj (w := e.W) (i := i.val) (j := j.val) (by omega) (by omega)).mp
    (List.cons.inj h).2)

theorem row_inj {t u j l k h} (ht : t ≤ e.T) (hu : u ≤ e.T)
    (he : e.rowAddr t j k = e.rowAddr u l h) : t = u ∧ j = l ∧ k = h := by
  have eq := (List.cons.inj he).2
  obtain ⟨x, y⟩ := List.append_inj eq (by simp)
  obtain ⟨v, z⟩ := List.append_inj x (by simp)
  have := e.fits
  have digit {n : Nat} {i j : Fin n} (h : word (sizeBits n) i.val = word (sizeBits n) j.val) :
      i = j := by
    have l : n+2 < 2^sizeBits n := Nat.lt_log2_self
    exact Fin.ext ((word_inj (by omega) (by omega)).mp h)
  exact ⟨(word_inj (w := e.W) (i := t) (j := u) (by omega) (by omega)).mp v, digit z, digit y⟩

/-- Logical read-only tape: each input bit is prefixed by `1`; `0`
    switches to the saved candidate word. No input copy on a work tape. -/
def params (y : List Bool) := e.x.flatMap (fun b => [true, b]) ++ false :: y

theorem params_len (y : List Bool) : (e.params y).length = 2*e.x.length + (y.length+1) := by
  have aux (xs : List Bool) : (xs.flatMap (fun b => [true,b])).length = 2*xs.length := by
    induction xs <;> simp_all <;> omega
  simp [params, aux]

/-- The generator main stack initially contains the request. Allow this
    many additional bits even if the supplied work bound excludes it. -/
def allowance := e.U + e.addrLen

def sends (y a : List Bool) (v : Option Bool) : Prop :=
  ∃ b, v = some b ∧ Run e.gen.step e.gen.cost e.allowance (e.gen.start (e.params y) none a)
    (e.gen.stop (.lit b) [])

def reply (y a : List Bool) := Clock.query e.gen (e.params y) a e.allowance

theorem sends_iff (y a : List Bool) (v : Option Bool) :
    e.sends y a v ↔ v = e.reply y a ∧ v.isSome = true := by
  simp only [sends, ← Clock.query_eq_some_iff, reply]
  cases v <;> simp [eq_comm]

def invoke (y a : List Bool) : Prog (Option Bool) :=
  ⟨Clock.State e.gen, Clock.initial e.gen (e.params y) a e.allowance,
    Clock.step e.gen, fun s => Clock.cost e.gen s + a.length, Clock.read e.gen,
    fun s => (Usage.generator s).merge (.fixed a.length)⟩

def callCost :=
  4 * e.allowance + 2 * sizeBits (2*e.x.length + (e.p+1)) + sizeBits e.gen.states + 8 + e.addrLen

variable {e} {y : List Bool}

theorem invoke_run (hy : y.length = e.p) {a : List Bool} (ha : a.length ≤ e.addrLen) :
    (e.invoke y a).Runs e.callCost (e.reply y a) := by
  have r := Clock.query_run e.gen (e.params y) a e.allowance
  rw [Clock.budget_eq, params_len, hy] at r
  refine ⟨Clock.final e.gen (e.reply y a), ?_, rfl, rfl⟩
  exact r.map (step' := Clock.step e.gen) (cost' := fun s => Clock.cost e.gen s + a.length)
    (b' := e.callCost) id (fun _ _ h => h) (fun _ h => Nat.add_le_add h ha)

variable (e)

abbrev Data := Fin e.d.L → Option Bool
abbrev Table := Nat → Raw e.M e.W

def data (y : List Bool) : e.Data := fun i => e.reply y (e.netAddr i)
def table (y : List Bool) : e.Table := fun t j k => e.reply y (e.rowAddr t j k)

/-- A proof-side view, never put into a transition or a caller register. -/
def tape {n : Nat} (bits : Fin n → Option Bool) := List.ofFn fun i => (bits i).getD false

def bit (y : List Bool) (i : Fin e.d.L) : Prog Bool :=
  (e.invoke y (e.netAddr i)).bind fun v => .ret (v.getD false)

def full (y : List Bool) : Prog Bool :=
  every fun i : Fin e.d.L => (e.invoke y (e.netAddr i)).bind fun v => .ret v.isSome

def allData (y : List Bool) := testAll fun i => (e.data y i).isSome

def bitCost := max e.callCost 3
def fullCost := sizeBits (e.d.L+1) + 1 + max e.bitCost 2

variable {e}

theorem bit_run (hy : y.length = e.p) (i : Fin e.d.L) :
    (e.bit y i).Runs e.bitCost ((tape (e.data y))[i.val]?.getD false) := by
  simp only [tape, List.getElem?_ofFn, i.isLt, dite_true, Option.getD_some]
  unfold bit
  refine Runs.bind (c := 1) (invoke_run hy (e.net_len i)) ?_
  exact ret_run _

theorem full_run (hy : y.length = e.p) : (e.full y).Runs e.fullCost (e.allData y) := by
  unfold full allData
  apply every_run (b := e.bitCost)
  intro i
  refine Runs.bind (c := 1) (invoke_run hy (e.net_len i)) ?_
  exact ret_run _

#print axioms net_inj
#print axioms row_inj
#print axioms sends_iff
#print axioms invoke_run
#print axioms bit_run
#print axioms full_run

end Instance
end CCV.HistoryVerifier
