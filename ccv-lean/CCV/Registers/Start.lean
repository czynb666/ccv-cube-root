import CCV.Registers.Compile
import CCV.Generator.Drive

namespace CCV.Registers

open CCV.Generator CCV.Replay

variable {n d w i u S : Nat} {j : Fin d} {a : Query d}

/-- An input-address response is also the return convention of `Boot`. -/
theorem Yields.root_run (h : Yields n w a (start j i) (.inp u))
    (hi : i < 2^w) (hn : n < 2^w) (hs : d*w+1 ≤ S) :
    let M := a.gen j
    Run M.step M.cost S (M.start (parameter n) none (word w i)) (M.stop .inp (word w u)) :=
  (h.answers hi hn hs none).compile

theorem workspace {f g : Gen} {p x : List Bool} {s t : Boot.Cfg f g} {B : Nat}
    (run : Run (Boot.next p x) Boot.live B s t) :
    ∃ k, Run.iter (Boot.next p x) s k = some t ∧ Run.peak (Boot.next p x) Boot.live s k ≤ B ∧
      Boot.workspace p x s k ≤ 9*B+16 := by
  obtain ⟨k, hk, le⟩ := run.to_iter
  exact ⟨k, hk, le, Nat.le_trans (Boot.workspace_le _ _ _ _) (by omega)⟩

#print axioms Yields.root_run
#print axioms workspace

end CCV.Registers
