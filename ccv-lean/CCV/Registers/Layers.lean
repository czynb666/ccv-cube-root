import CCV.Registers.Decode
import CCV.Registers.Compile

namespace CCV.Registers.Decode

open CCV.Sharing CCV.Replay

variable {d n w k i : Nat} {s : Bank (d+9)} {a : Layers} {p : List Bool} {q : Option Bool}

theorem unpack_exec (hf : Fits w s) (hh : Header a i s) (hp : a.inputs ≤ i)
    (hi : i < (a.dag k).size) (hw : (a.dag k).size < 2^w) (hn : num p < 2^w) :
    ∃ t u j, t < k ∧ u < a.width ∧ j < slots a.height ∧ i = a.base t u + j ∧
      Generator.Exec p q ((d+9)*w+1) (split d).lower (memory p w s)
        (memory p w (fields s (slots a.height) t u j (a.base t u))) := by
  obtain ⟨t,u,j,ht,hu,hj,e,h⟩ := unpack (n := num p) hf hh hp hi hw
  exact ⟨t,u,j,ht,hu,hj,e,h.exec (by omega) hf hn (Nat.le_refl _)⟩

def program (load : Stmt (d+9)) (body : Query (d+9)) : Query (d+9) :=
  .pre load (.branch (.reg (r d 0)) (.reg (r d 1)) (.inp (r d 0)) (.pre (split d) body))

/-- The remaining layout-specific obligation is the local expression walk.
    The input address, layer, lane, slot count, slot and base are already present. -/
def Local (n w k i : Nat) (a : Layers) (body : Query (d+9)) (s : Bank (d+9)) : Prop :=
  ∀ t u j, t < k → u < a.width → j < slots a.height → i = a.base t u + j →
    Yields n w body (fields s (slots a.height) t u j (a.base t u))
      (Cursor.walk (Cursor.view (a.wire a.inputs id)) a.height (a.body t u) (a.base t u) j)

variable {load : Stmt (d+9)} {body : Query (d+9)}

theorem yields (ok : a.Valid k) (hn : n < 2^w) (hi : i < (a.dag k).size)
    (hw : (a.dag k).size < 2^w) (hr : Runs n w load (start (r d 0) i) s)
    (hh : Header a i s) (localWalk : Local n w k i a body s) :
    Yields n w (program load body) (start (r d 0) i) ((a.dag k).gate i) := by
  refine .pre hr ?_
  by_cases lt : i < a.inputs
  · rw [a.query_eq ok hi, Layers.query, ite_eq_left lt]
    refine .yes (by rw [Arg.val, Arg.val, hh.addr, hh.inputs]; exact lt) ?_
    rw [← hh.addr]
    exact .inp
  have hf := hr.fits hn (Fits.start _ (Nat.lt_trans hi hw))
  obtain ⟨t,u,j,ht,hu,hj,e,h⟩ := unpack (n := n) hf hh (Nat.le_of_not_lt lt) hi hw
  have out := localWalk t u j ht hu hj e
  rw [Cursor.walk_slot] at out
  refine .no (by rw [Arg.val, Arg.val, hh.addr, hh.inputs]; omega) (.pre h ?_)
  rw [e, a.gate_at ok ht hu hj]
  exact out

/-- Both the header computation and the local walk are fixed register programs.
    No partial machine, input advice or time bound is an argument. -/
theorem uniform {f : Nat → Layers} {levels : Nat → Nat} {e : Nat}
    (he : 0 < e) (ok : ∀ n, (f n).Valid (levels n))
    (size : ∀ n, ((f n).dag (levels n)).size ≤ (n+2)^e)
    (code : ∀ n i, i < ((f n).dag (levels n)).size →
      ∃ s, Runs n (e*sizeBits n) load (start (r d 0) i) s ∧ Header (f n) i s ∧
        Local n (e*sizeBits n) (levels n) i (f n) body s) :
    LogUniform ((program load body).gen (r d 0)) (fun n => (f n).dag (levels n)) e ((d+9)*e+1) := by
  refine Query.uniform he size (fun n => Nat.le_trans (Nat.le_add_right _ _) (size n)) ?_
  intro n i hi
  obtain ⟨s,hr,hh,localWalk⟩ := code n i hi
  refine yields (ok n) (param_fits n he) hi (Nat.lt_of_le_of_lt (size n) ?_) hr hh localWalk
  rw [Nat.mul_comm e, Nat.pow_mul]
  exact Nat.pow_lt_pow_left (show n+2 < 2^sizeBits n from Nat.lt_log2_self) (by omega)

#print axioms unpack_exec
#print axioms yields
#print axioms uniform

end CCV.Registers.Decode
