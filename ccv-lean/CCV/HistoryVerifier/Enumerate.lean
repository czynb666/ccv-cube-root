import CCV.HistoryVerifier.Trial

namespace CCV.HistoryVerifier.Instance
open Replay Prog

variable (e : Instance)

/-- After the first successful trial, only the answer is retained. The
    remaining counter positions perform no generator or network calls. -/
def search (t : Fin (e.T+1)) (q : Bit e.M e.T) : Prog (Option Bool) :=
  loop (n := 2^e.p) none fun i v => match v with
    | some a => .ret (some a)
    | none => e.trial (word e.p i.val) t q

def space (w : Nat) := sizeBits (2^e.p+1) + 2 + max 2 (e.trialCost w)

private def Seen (legal : Semantics) (k : Nat) := ∃ i, i < k ∧ e.Good legal (word e.p i)

private theorem seen_succ (legal : Semantics) (k : Nat) :
    e.Seen legal (k+1) ↔ e.Seen legal k ∨ e.Good legal (word e.p k) := by
  constructor
  · rintro ⟨i, hi, h⟩
    by_cases eq : i = k
    · subst i; exact Or.inr h
    · exact Or.inl ⟨i, by omega, h⟩
  · rintro (⟨i, hi, h⟩ | h)
    · exact ⟨i, by omega, h⟩
    · exact ⟨k, by omega, h⟩

theorem covers (y : List Bool) (hy : y.length = e.p) :
    ∃ i : Fin (2^e.p), word e.p i.val = y := by
  rw [← hy]
  exact ⟨⟨num y, Generator.Param.num_lt y⟩, Generator.Unary.word_num y⟩

private theorem seen_all (legal : Semantics) : e.Seen legal (2^e.p) ↔ e.Promise legal := by
  constructor
  · rintro ⟨i, _, h⟩
    exact ⟨word e.p i, length_word .., h⟩
  · rintro ⟨y, hy, h⟩
    obtain ⟨i, hi⟩ := e.covers y hy
    exact ⟨i.val, i.isLt, hi ▸ h⟩

variable {e} {legal : Semantics} {w : Nat}

/-- The invariant about prior witnesses is a proof, not a decision
    procedure in `search`. This also covers `p=0` (one empty word). -/
theorem search_run (hd : e.d.Implements legal w) (t : Fin (e.T+1)) (q : Bit e.M e.T) :
    ∃ v, (e.search t q).Runs (e.space w) v ∧
      (e.Promise legal ↔ v = some (truth e.x t q)) ∧ (¬e.Promise legal ↔ v = none) := by
  classical
  let x := fun k => if e.Seen legal k then some (truth e.x t q) else none
  refine ⟨x (2^e.p), ?_, ?_⟩
  · unfold search space
    refine loop_run (b := max 2 (e.trialCost w)) x (by simp [x, Seen]) ?_
    intro i
    by_cases h : e.Seen legal i.val
    · have hs := (e.seen_succ legal i.val).mpr (Or.inl h)
      simp only [x, ite_eq_left h, ite_eq_left hs]
      exact (ret_run _).mono (Nat.le_max_left ..)
    · obtain ⟨v, r, good, bad⟩ := trial_run hd (length_word e.p i.val) t q
      have ev : x (i.val+1) = v := by
        unfold x
        split
        next hs => exact (good.mp (((e.seen_succ legal i.val).mp hs).resolve_left h)).symm
        next hs => exact (bad.mp (fun g => hs ((e.seen_succ legal i.val).mpr (.inr g)))).symm
      rw [ev, show x i.val = none from ite_eq_right h]
      exact r.mono (Nat.le_max_right ..)
  · rw [← e.seen_all legal]
    by_cases h : e.Seen legal (2^e.p) <;> simp [x, h]

theorem recover (hd : e.d.Implements legal w) (ok : e.Promise legal)
    (t : Fin (e.T+1)) (q : Bit e.M e.T) :
    (e.search t q).Runs (e.space w) (some (truth e.x t q)) := by
  obtain ⟨_, hr, hv, _⟩ := search_run hd t q
  rwa [← hv.mp ok]

theorem reject (hd : e.d.Implements legal w) (bad : ¬e.Promise legal)
    (t : Fin (e.T+1)) (q : Bit e.M e.T) : (e.search t q).Runs (e.space w) none := by
  obtain ⟨_, hr, _, hv⟩ := search_run hd t q
  rwa [← hv.mp bad]

#print axioms covers
#print axioms search_run
#print axioms recover
#print axioms reject

end CCV.HistoryVerifier.Instance
