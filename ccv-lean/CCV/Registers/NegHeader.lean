import CCV.Registers.NegDag
import CCV.Registers.Layers

namespace CCV.Registers.Neg

open CCV.Sharing CCV.Series CCV.Replay

variable {n w i : Nat}

private def grow : Stmt 9 := .loop (.reg 4) .param
  (.seq (.add 4 (.reg 4) (.reg 4) false) (.inc 3))

def load : Stmt 9 := .seq (.set 1 .param) <| .seq (.set 2 .param) <|
  .seq (.set 3 .zero) (.seq (.inc 4) grow)

private def seed (n i h : Nat) :=
  put (put (put (put (start (d := 9) 0 i) 1 n) 2 n) 3 h) 4 (2^h)

private theorem bump (i h : Nat) (hf : 2^(h+1) < 2^w) (he : h+1 < 2^w) :
    Runs n w (.seq (.add 4 (.reg 4) (.reg 4) false) (.inc 3)) (seed n i h) (seed n i (h+1)) := by
  rw [Nat.pow_succ, Nat.mul_two] at hf
  refine .seq (.add hf) (Runs.trans_eq (.add he) ?_)
  funext r
  by_cases h4 : r = 4
  · subst r; exact (show 2^h+2^h = 2^(h+1) by rw [Nat.pow_succ, Nat.mul_two])
  by_cases h3 : r = 3
  · subst r; rfl
  simp only [seed, put_away h4, put_away h3]

private theorem grow_runs (i h k : Nat) (e : h+k = rounds n) (hp : 2^rounds n < 2^w)
    (hh : rounds n < 2^w) : Runs n w grow (seed n i h) (seed n i (rounds n)) := by
  induction k generalizing h with
  | zero =>
    rw [show h = rounds n from e]
    exact .stop (rounds_cover n)
  | succ k ih =>
    have lt : 2^h < n := Nat.lt_of_not_ge (fun le => by
      have := (rounds_spec n h).mpr le
      omega)
    have fit : 2^(h+1) < 2^w := Nat.lt_of_le_of_lt
      (Nat.pow_le_pow_right (by decide) (show h+1 ≤ rounds n by omega)) hp
    exact .more lt (bump i h fit (by omega)) (ih _ (by omega))

def loaded (n i : Nat) := seed n i (rounds n)

theorem header (n i : Nat) : Decode.Header (d := 0) (layout n) i (loaded n i) :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem slack (n : Nat) : (family n).size < 2^(6*sizeBits n) := by
  refine Nat.lt_of_le_of_lt (gates n) ?_
  rw [Nat.mul_comm 6, Nat.pow_mul]
  exact Nat.pow_lt_pow_left (show n+2 < 2^sizeBits n from Nat.lt_log2_self) (by decide)

theorem load_runs (n i : Nat) : Runs n (6*sizeBits n) load (start 0 i) (loaded n i) := by
  have hn := param_fits n (k := 6) (by decide)
  have hp : 2^rounds n < 2^(6*sizeBits n) := Nat.pow_lt_pow_right (by decide) (by
    have := rounds_le n
    have : 0 < sizeBits n := Nat.succ_pos _
    omega)
  have small (k : Nat) : k < 2^k := by
    induction k with
    | zero => decide
    | succ k ih => rw [Nat.pow_succ]; omega
  have h1 : 1 < 2^(6*sizeBits n) := Nat.lt_of_le_of_lt (Nat.two_pow_pos _) hp
  exact .seq (.set 1 hn) (.seq (.set 2 hn) (.seq (.set 3 (Nat.two_pow_pos _)) (.seq (.add h1)
    (grow_runs i 0 _ (Nat.zero_add _) hp (Nat.lt_trans (small _) hp)))))

#print axioms header
#print axioms load_runs

end CCV.Registers.Neg
