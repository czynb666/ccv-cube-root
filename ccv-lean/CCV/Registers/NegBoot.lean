import CCV.Registers.Neg
import CCV.Registers.Start

namespace CCV.Registers.Neg

open CCV.Sharing CCV.Replay CCV.Series CCV.Generator

variable {n u : Nat}

def output (n u : Nat) := (layout n).wire n id (n*n+u)

theorem output_eq (hu : u < n) :
    output n u = slots (rounds n)*(n*n-n+u) + n + (slots (rounds n)-1) := by
  have ge := Nat.le_mul_of_pos_right n (Nat.zero_lt_of_lt hu)
  rw [output, Layers.wire, ite_eq_right (show ¬n*n+u < (layout n).inputs from
    (show ¬n*n+u < n by omega)), root]
  change n + (n*n+u-n)*slots (rounds n) + (slots (rounds n)-1) = _
  rw [show n*n+u-n = n*n-n+u by omega, Nat.mul_comm, Nat.add_comm n]

def rootProgram : Query 9 := .pre load <|
  .pre (.slotsOf 4 7 (.reg 3)) <|
  .pre (Recipes.mul 5 7 .param .param) <|
  .pre (.sub 5 (.reg 5) .param false) <|
  .pre (.add 5 (.reg 5) (.reg 0) false) <|
  .pre (Recipes.mul 6 7 (.reg 4) (.reg 5)) <|
  .pre (.add 6 (.reg 6) .param false) <|
  .pre (.dec 4) <| .pre (.add 6 (.reg 6) (.reg 4) false) (.inp 6)

def rootGen := rootProgram.gen 0

theorem root_query (hu : u < n) : Yields n (6*sizeBits n) rootProgram (start 0 u) (.inp (output n u)) := by
  let w := 6*sizeBits n
  have hn := param_fits n (k := 6) (by decide)
  have hf := (load_runs n u).fits hn (Fits.start _ (Nat.lt_trans hu hn))
  have hs := (limits n (Nat.zero_lt_of_lt hu)).2
  have cap := slack n
  have out : output n u < 2^w := Nat.lt_trans (correct [] hu).1 cap
  have mul : n*n < 2^w := by
    have := Nat.mul_le_mul_left n (Nat.le_mul_of_pos_right n (slots_pos (rounds n)))
    rw [size] at cap
    unfold w; omega
  have ge := Nat.le_mul_of_pos_right n (Nat.zero_lt_of_lt hu)
  have m : n*n-n+u < 2^w := by omega
  rw [output_eq hu] at out ⊢
  have fit : slots (rounds n)*(n*n-n+u)+n < 2^w := by omega
  refine .pre (load_runs n u) (.pre (Runs.slotsOf (by decide) (hf 3) hs) ?_)
  refine .pre (Recipes.mul_runs _ _ _ _ (by decide) (by intro e; cases e) (by intro e; cases e)
    hn mul) (.pre .sub (.pre (.add m) ?_))
  refine .pre (Recipes.mul_runs _ _ _ _ (by decide) (by intro e; cases e) (by intro e; cases e) m
    (show slots (rounds n)*(n*n-n+u) < 2^w by omega)) ?_
  exact .pre (.add fit) (.pre .sub (.pre (.add out) .inp))

def initial (n u : Nat) := Boot.start rootGen gen (parameter n) (word (6*sizeBits n) u)

def budget (n : Nat) := 61*sizeBits n + 4*(n*(rounds n+1))

theorem run (x : List Bool) (hu : u < n) :
    Run (Boot.next (parameter n) x) Boot.live (budget n) (initial n u)
      (.eval (final gen (word (6*sizeBits n) (output n u)) (result (rounds n) n (x[u]?.getD false)))) := by
  have hn := param_fits n (k := 6) (by decide)
  have r := (root_query hu).root_run (Nat.lt_trans hu hn) hn (Nat.le_refl _)
  obtain ⟨hit,he,hd⟩ := correct x hu
  change (family n).depth (output n u) ≤ n*(rounds n+1) at hd
  have : 0 < sizeBits n := Nat.succ_pos _
  rw [← he]
  exact Boot.run r (uniform.implements n) x hit (by unfold budget; omega) (by unfold budget output at *; omega)

theorem evaluate (x : List Bool) (hu : u < n) :
    let s := initial n u
    ∃ t, Run.iter (Boot.next (parameter n) x) s t = some (.eval (final gen
        (word (6*sizeBits n) (output n u)) (result (rounds n) n (x[u]?.getD false)))) ∧
      Run.peak (Boot.next (parameter n) x) Boot.live s t ≤ budget n ∧
      Boot.workspace (parameter n) x s t ≤ 9*budget n+16 := workspace (run x hu)

theorem solve (x : List Bool) (hu : u < n) :
    Boot.solve rootGen gen (parameter n) x (word (6*sizeBits n) u)
      (Boot.accessible (run x hu) rfl) = some (result (rounds n) n (x[u]?.getD false)) :=
  Boot.solve_eq (run x hu)

#print axioms root_query
#print axioms evaluate
#print axioms solve

end CCV.Registers.Neg
