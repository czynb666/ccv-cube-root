import CCV.Registers.PostWalk
import CCV.Registers.Start

namespace CCV.Registers.Post

open CCV.Replay CCV.Generator CCV.Series CCV.Sharing

def gen (op : Op) := (program op).gen addr

theorem uniform (op : Op) : LogUniform (gen op) (family op) 3 19 :=
  Query.uniform (by decide) (gates op) (inputs op) (query op)

theorem frozen (op : Op) : LogUniform (Frozen.freeze (gen op)).machine (family op) 3 19 := by
  rw [Frozen.exact]; exact uniform op

def rootProgram : Query 6 := .pre prepare <|
  .pre (.sub span (.reg span) .param false) <|
  .pre (.add span (.reg span) (.reg span) false) <|
  .pre (.add addr (.reg span) (.reg addr) false) (.inp addr)

def rootGen := rootProgram.gen addr

variable {n i : Nat}

theorem root_query (hi : i < n) : Yields n (3*sizeBits n) rootProgram (start addr i)
    (.inp (output n (rounds n) i)) := by
  obtain ⟨cap, hp⟩ := bounds n
  have hv := volume_eq n (rounds n)
  refine .pre (prepare_runs i hp (by omega)) (.pre .sub (.pre (.add ?_) (.pre (.add ?_) ?_)))
  · change volume n (rounds n) - n + (volume n (rounds n) - n) < 2^(3*sizeBits n)
    omega
  · change volume n (rounds n) - n + (volume n (rounds n) - n) + i < 2^(3*sizeBits n)
    omega
  · rw [show output n (rounds n) i = volume n (rounds n)-n + (volume n (rounds n)-n) + i by
      unfold output; omega]
    exact .inp

def initial (op : Op) (n i : Nat) := Boot.start rootGen (gen op) (parameter n) (word (3*sizeBits n) i)

theorem run (op : Op) (x : List Bool) (hi : i < n) :
    Run (Boot.next (parameter n) x) Boot.live (26*sizeBits n) (initial op n i)
      (.eval (final (gen op) (word (3*sizeBits n) (output n (rounds n) i))
        (reduce op x n i (rounds n) 0))) := by
  have hn := param_fits n (k := 3) (by decide)
  have r := (root_query hi).root_run (Nat.lt_trans hi hn) hn (Nat.le_refl _)
  obtain ⟨hit, hd, he⟩ := correct op x (rounds n) hi
  have := rounds_le n
  have : 0 < sizeBits n := Nat.succ_pos _
  rw [← he]
  apply Boot.run r ((uniform op).implements n) x hit (by omega)
  unfold family
  omega

theorem evaluate (op : Op) (x : List Bool) (hi : i < n) :
    let s := initial op n i
    let B := 26*sizeBits n
    ∃ t, Run.iter (Boot.next (parameter n) x) s t =
      some (.eval (final (gen op) (word (3*sizeBits n) (output n (rounds n) i))
        (reduce op x n i (rounds n) 0))) ∧
      Run.peak (Boot.next (parameter n) x) Boot.live s t ≤ B ∧
      Boot.workspace (parameter n) x s t ≤ 9*B+16 := workspace (run op x hi)

theorem solve (op : Op) (x : List Bool) (hi : i < n) :
    Boot.solve rootGen (gen op) (parameter n) x (word (3*sizeBits n) i)
      (Boot.accessible (run op x hi) rfl) = some (reduce op x n i (rounds n) 0) :=
  Boot.solve_eq (run op x hi)

#print axioms uniform
#print axioms frozen
#print axioms root_query
#print axioms evaluate
#print axioms solve

end CCV.Registers.Post
