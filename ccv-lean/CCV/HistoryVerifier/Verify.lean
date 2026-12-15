import CCV.HistoryVerifier.Rescan

namespace CCV.HistoryVerifier
open Prog Schedule Replay

namespace Prog

def both (p q : Prog Bool) := p.bind fun a => q.bind fun b => ret (a && b)

theorem Runs.both {p q : Prog Bool} {b c : Nat} {a v : Bool} (hp : p.Runs b a) (hq : q.Runs c v) :
    (p.both q).Runs (max b c + 3) (a && v) := by
  refine Runs.mono (b := max b (1 + max c 2)) ?_ (by omega)
  unfold Prog.both
  refine Runs.bind (c := max c 2) hp ?_
  refine Runs.bind (c := 1) hq ?_
  exact ret_run _

end Prog

namespace Verify

variable {M : Machine} {W T b : Nat} {get : Reader M W} {u : Nat → Entry M W}

def verify (get : Reader M W) (x : List Bool) (T : Nat) : Prog Bool :=
  let well := every fun t : Fin (T+1) => (get t.val).bind fun z => .ret (valid z)
  let first := (get 0).bind fun z => Prog.ret (initialCheck x (fun _ => decode z))
  let steps := every fun t : Fin T => one get x t.val
  let last := (get T).bind fun z => Prog.ret (finalCheck (fun _ => decode z) T)
  well.both ((first.both steps).both last)

def pass (u : Nat → Entry M W) (x : List Bool) (T : Nat) :=
  testAll (fun t : Fin (T+1) => valid (u t.val)) && check x (rows u) T

theorem pass_iff {x : List Bool} : pass u x T = true ↔
    (∀ t, t ≤ T → valid (u t) = true) ∧ ∀ t, t ≤ T → rows u t = trueRow M x T t := by
  rw [pass, Bool.and_eq_true, testAll_iff, check_iff]
  exact and_congr ⟨fun f t ht => f ⟨t, Nat.lt_succ_of_le ht⟩,
    fun f t => f _ (Nat.le_of_lt_succ t.isLt)⟩ Iff.rfl

theorem verify_run (hg : Reads get u T b) (x : List Bool) :
    (verify get x T).Runs (b + 8 * frame M W T) (pass u x T) := by
  let B := max b (width (Entry M W) + 1)
  have well (t : Fin (T+1)) : ((get t.val).bind fun z => Prog.ret (valid z)).Runs B
      (valid (u t.val)) := by
    refine Runs.bind (c := 1) (hg t.val (by omega)) ?_
    exact ret_run _
  have first : ((get 0).bind fun z => Prog.ret (initialCheck x (fun _ => decode z))).Runs B
      (initialCheck x (rows u)) := by
    refine Runs.bind (c := 1) (hg 0 (Nat.zero_le _)) ?_
    exact ret_run _
  have last : ((get T).bind fun z => Prog.ret (finalCheck (fun _ => decode z) T)).Runs B
      (finalCheck (rows u) T) := by
    refine Runs.bind (c := 1) (hg T (Nat.le_refl _)) ?_
    exact ret_run _
  have steps := every_run (fun t : Fin T => one_run hg x t.isLt)
  rw [pass, check_eq_allFin]
  refine ((every_run well).both ((first.both steps).both last)).mono ?_
  have := log_mono (show T+1 ≤ T+2 by omega)
  rw [show T+1+1 = T+2 by omega]
  unfold frame B; omega

end Verify

/-- Bit coordinates of the binary history: configurations and outgoing
    writes, including the distinction between no write and writing zero. -/
inductive Bit (M : Machine) (T : Nat) where
  | state (k : Fin (sizeBits M.states))
  | inputHead (k : Fin (sizeBits T))
  | workHead (i : Fin M.tapes) (k : Fin (sizeBits T))
  | writes (i : Fin M.tapes)
  | write (i : Fin M.tapes) (k : Fin M.width)
  | work (i : Fin M.tapes) (j : Fin (T+1)) (k : Fin M.width)

variable {M : Machine} {T W b : Nat}

def Bit.target : Bit M T → Nat
  | .work _ j _ => j.val
  | _ => 0

def Bit.select (q : Bit M T) (r : Row M) (v : Verify.View M) : Bool :=
  match q with
  | .state k => r.state.val.testBit k.val
  | .inputHead k => r.inputHead.testBit k.val
  | .workHead i k => (r.workHead i).testBit k.val
  | .writes i => (r.write i).isSome
  | .write i k => ((r.write i).getD M.blank) k
  | .work i _ k => v i k

def truth (x : List Bool) (t : Fin (T+1)) (q : Bit M T) :=
  q.select (trueRow M x T t.val) (fun i => (run M x t.val).work i q.target)

namespace Verify

def query (get : Reader M W) (t : Fin (T+1)) (q : Bit M T) : Prog Bool :=
  (get t.val).bind fun r =>
  (cells get t.val (fun _ => q.target)).bind fun v =>
  .ret (q.select (decode r) v)

def result (u : Nat → Entry M W) (t : Fin (T+1)) (q : Bit M T) :=
  q.select (rows u t.val) (fun i => cell (rows u) t.val i q.target)

theorem query_run {get : Reader M W} {u : Nat → Entry M W} (hg : Reads get u T b)
    (t : Fin (T+1)) (q : Bit M T) :
    (query get t q).Runs (b + 4*frame M W T) (result u t q) := by
  have ht := Nat.le_of_lt_succ t.isLt
  let C := max (b + 2*frame M W T) (width (View M)+1)
  unfold query
  refine Runs.mono (b := max b (width (Entry M W)+C)) ?_ ?_
  · refine Runs.bind (c := C) (hg _ ht) ?_
    refine Runs.bind (c := 1) (cells_run hg ht (fun _ => q.target)) ?_
    exact ret_run _
  · unfold C frame; omega

theorem result_eq {x : List Bool} {u : Nat → Entry M W} (ok : pass u x T = true)
    (t : Fin (T+1)) (q : Bit M T) : result u t q = truth x t q := by
  have ht := Nat.le_of_lt_succ t.isLt
  have h := check_iff.mpr (pass_iff.mp ok).2
  rw [result, truth, check_sound h _ ht]
  exact congrArg _ (funext fun i => cell_correct h ht i q.target)

#print axioms pass_iff
#print axioms verify_run
#print axioms query_run
#print axioms result_eq

end Verify
end CCV.HistoryVerifier
