import CCV.Generator.Mux
import CCV.Generator.Multiply
import CCV.Generator.Drive

namespace CCV.Generator.Mux

open CCV.Replay Address

def rootCmd : Cmd := .seq (Multiply.mul 15) (.seq Param.add (.seq (Param.addC true)
  (Unary.addConst 14)))

def rootGen := (Prog.pre rootCmd (.ret .inp)).compile

variable {n w j : Nat}

theorem root_run (n w j : Nat) :
    Run rootGen.step rootGen.cost (w+15) (rootGen.start (parameter n) none (word w j))
      (rootGen.stop .inp (word w (inputs n + j*15 + 14))) := by
  have h : w ≤ w+15 := by omega
  have mul : Sends n w (w+15) (Multiply.mul 15) j (15*j) :=
    fun _ => Multiply.mul_exec (by decide) w j (Nat.le_refl _)
  have route : Sends n w (w+15) rootCmd j (inputs n + j*15 + 14) := by
    rw [show inputs n + j*15 + 14 = 15*j+n+0+n+true.toNat+14 by simp [inputs]; omega]
    exact mul.seq ((Sends.add h false).seq ((Sends.add h true).seq (Sends.offset h 14)))
  exact Done.compile (a := .pre rootCmd (.ret .inp)) (.pre (route none) (.ret (by simp)))

def query (n j : Nat) := Boot.start rootGen program.compile (parameter n) (word (3*sizeBits n) j)

def value (n j : Nat) (x : List Bool) : Bool :=
  if x[n]?.getD false then x[j]?.getD false else x[right n j]?.getD false

theorem bit_run (x : List Bool) (hj : j < n) :
    Run (Boot.next (parameter n) x) Boot.live (16 + 14 * sizeBits n) (query n j)
      (.eval (final program.compile (word (3 * sizeBits n) (inputs n + j*15 + 14))
        (value n j x))) := by
  obtain ⟨hi, hd, he⟩ := output x hj
  unfold value
  rw [← he]
  exact Boot.run (root_run _ _ _) (uniform.implements n) x hi (by omega) (by omega)

/-- The initial word is a bit position, not the absolute DAG root. -/
theorem bit_space (x : List Bool) (hj : j < n) :
    let s := query n j
    let b := 16 + 14 * sizeBits n
    ∃ t, Run.iter (Boot.next (parameter n) x) s t =
        some (.eval (final program.compile (word (3 * sizeBits n) (inputs n + j*15 + 14))
          (value n j x))) ∧
      Run.peak (Boot.next (parameter n) x) Boot.live s t ≤ b ∧
      Boot.workspace (parameter n) x s t ≤ 9*b+16 := by
  obtain ⟨t, ht, hb⟩ := (bit_run x hj).to_iter
  exact ⟨t, ht, hb, Nat.le_trans (Boot.workspace_le _ _ _ _) (by omega)⟩

theorem bit_solve (x : List Bool) (hj : j < n) :
    Boot.solve rootGen program.compile (parameter n) x (word (3*sizeBits n) j)
      (Boot.accessible (bit_run x hj) rfl) = some (value n j x) :=
  Boot.solve_eq (bit_run x hj)

#print axioms root_run
#print axioms bit_space
#print axioms bit_solve

end CCV.Generator.Mux
