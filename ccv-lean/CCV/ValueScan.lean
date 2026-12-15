import CCV.HistoryVerifier.Mixed
import CCV.HistoryVerifier.Loop
import CCV.HistoryVerifier.Workspace
import CCV.FullGraph.Answers

namespace CCV.ValueScan
open Replay Generator Model FullGraph
open FullGraph.Packet (RunsAt request pack target)
open HistoryVerifier (Prog Usage)
open MixedRoots (Root valueNo valueNo_lt)

variable {N P m k e c d : Nat}

/-- A missing port has code zero. The outer option is reserved for rejection. -/
abbrev Code (N : Nat) := Fin (N+5)

def code (u : Option (Val N)) : Code N := ⟨valueNo u,valueNo_lt u⟩

def label : Code N → Option (Val N)
  | ⟨0,_⟩ => none
  | ⟨1,_⟩ => some (.bit false)
  | ⟨2,_⟩ => some (.bit true)
  | ⟨3,_⟩ => some (.plane .bot)
  | ⟨4,_⟩ => some (.plane .top)
  | ⟨t+5,h⟩ => some (.plane (.atom ⟨t,by omega⟩))

theorem code_label (j : Code N) : code (label j) = j := by
  match j with
  | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨_+5,_⟩ => rfl

theorem label_code (u : Option (Val N)) : label (code u) = u := by
  rcases u with _ | ((_ | _) | (_ | j | _)) <;> rfl

def call (f g : Gen) (z W : Nat) (xs : List Bool) (q : Root P N) : Prog Bool where
  Cfg := Boot.Cfg f g
  start := Boot.start f g (parameter z) (word W (request q))
  step := Boot.next (parameter z) xs
  cost := Boot.live
  read
    | .eval s => Replay.answer s
    | .address _ => none
  usage := Usage.evaluator

theorem call_run {f g : Gen} {z W r s D B j : Nat} {C : Dag} (xs : List Bool) (q : Root P N)
    (h : RunsAt f g z W r s D B C j (request q)) : (call f g z W xs q).Runs B (C.eval xs j) := by
  obtain ⟨t,ht,_,hb⟩ := h.trace xs
  exact ⟨_, Run.of_iter ht (Nat.le_trans (HistoryVerifier.Mixed.live_le ..) hb), rfl, rfl⟩

def search (read : Root P N → Prog Bool) (u : Fin (2*P)) :=
  Prog.loop (none : Option (Code N)) fun j : Code N => fun acc =>
    (read (.value u (label j))).bind fun hit => Prog.ret (if hit then some j else acc)

def cost (N b : Nat) := sizeBits (N+5+1) + (sizeBits (N+5)+1) + max b (1+(sizeBits (N+5)+1))

private theorem scan_step (j t : Code N) (v : Bool) (h : v = true ↔ t = j) :
    (if v then some j else if t.val < j.val then some t else none) =
      (if t.val < j.val+1 then some t else none) := by
  by_cases e : t = j
  · rw [ite_eq_left (h.mpr e), e,ite_eq_left (Nat.lt_succ_self _)]
  · have he : t.val ≠ j.val := fun f => e (Fin.ext f)
    rw [ite_eq_right (mt h.mp e)]
    split <;> split <;> first | rfl | omega

variable {read : Root P N → Prog Bool} {ans : Root P N → Bool} {b : Nat}

theorem search_run (hr : ∀ q, (read q).Runs b (ans q)) (u : Fin (2*P)) {x : Option (Val N)}
    (hx : ∀ y, ans (.value u y) = true ↔ x = y) :
    (search read u).Runs (cost N b) (some (code x)) := by
  let next := fun j => if (code x).val < j then some (code x) else none
  have he : next (N+5) = some (code x) := ite_eq_left (code x).isLt
  rw [← he]
  apply Prog.loop_run (b := max b (1+(sizeBits (N+5)+1))) next (ite_eq_right (Nat.not_lt_zero _))
  intro j
  have hit : ans (.value u (label j)) = true ↔ code x = j := by
    rw [hx]
    exact ⟨fun h => h.symm ▸ code_label j,fun h => (label_code x).symm.trans (congrArg label h)⟩
  refine (hr _).bind (c := sizeBits (N+5)+1) ?_
  rw [show next (j.val+1) = _ from (scan_step j (code x) _ hit).symm]
  exact Prog.ret_run _

def checked (read : Root P N → Prog Bool) (u : Fin (2*P)) :=
  (read .flag).bind fun ok => if ok then search read u else Prog.ret none

theorem checked_run (hr : ∀ q, (read q).Runs b (ans q)) (u : Fin (2*P))
    {v : Option (Store (Val N))}
    (hf : ans .flag = false ↔ v = none)
    (hs : ∀ q, (ans .flag && ans q) = true ↔ ∃ s, v = some s ∧ q.Matches s) :
    (checked read u).Runs (max b (1+cost N b)) (v.map fun s => code (s.out u)) := by
  unfold checked
  refine (hr .flag).bind (c := cost N b) ?_
  cases v with
  | none =>
    rw [hf.mpr rfl,ite_eq_right (by decide),Option.map_none]
    exact (Prog.ret_run _).mono (Nat.le_trans (Nat.le_add_left ..) (Nat.le_add_right ..))
  | some s =>
    have h : ans .flag = true := by cases he : ans .flag with
      | false => cases hf.mp he
      | true => rfl
    rw [ite_eq_left h,Option.map_some]
    apply search_run hr
    intro y
    simpa only [h,Bool.true_and,Option.some.injEq,exists_eq_left',Root.Matches] using hs (.value u y)

#print axioms code_label
#print axioms label_code
#print axioms call_run
#print axioms checked_run

end CCV.ValueScan
