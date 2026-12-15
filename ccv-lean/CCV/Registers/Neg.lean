import CCV.Registers.NegHeader
import CCV.Registers.NegWalk

namespace CCV.Registers.Neg

open CCV.Sharing CCV.Replay CCV.Series

private def prior : Stmt 9 :=
  .seq (Recipes.mul 6 5 (.reg 4) .param) <|
  .seq (.sub 8 (.reg 8) (.reg 6) false) <|
  .seq (.dec 4) (.add 8 (.reg 8) (.reg 4) false)

private def route : Stmt 9 :=
  .branch .zero (.reg 6) prior (.seq (.set 8 (.reg 5)) (.dec 4))

private def ready : Query 9 := .pre (.add 1 .zero .zero true) (.pre (.inc 1) seek)

def body : Query 9 := .pre route ready

theorem limits (n : Nat) (hn : 0 < n) :
    n * slots (rounds n) < 2^(6*sizeBits n) ∧ slots (rounds n) < 2^(6*sizeBits n) := by
  have hs := slack n
  rw [size] at hs
  have := Nat.le_mul_of_pos_left (n * slots (rounds n)) hn
  have := Nat.le_mul_of_pos_left (slots (rounds n)) hn
  omega

theorem localWalk (n i : Nat) : Decode.Local (d := 0) n (6*sizeBits n) n i (layout n) body
    (loaded n i) := by
  intro t u j ht hu hj e
  change u < n at hu
  let h := rounds n
  let w := 6*sizeBits n
  let b := (layout n).base t u
  let src := (layout n).wire n id
  let s := Decode.fields (d := 0) (loaded n i) (slots h) t u j b
  change i = b + j at e
  change j < slots h at hj
  have hn : n < 2^w := param_fits _ (by decide : 0 < 6)
  have hw : 2 < 2^w := by
    have : 0 < sizeBits n := Nat.succ_pos _
    exact Nat.pow_lt_pow_right (a := 2) (by decide) (show 1 < w by unfold w; omega)
  have ⟨hs,hf⟩ := limits n (Nat.zero_lt_of_lt hu)
  change n * slots h < 2^w at hs
  change slots h < 2^w at hf
  have last (z : Bank 9) (h0 : z 0 = i) (h4 : z 4 = slots h-1) (h7 : z 7 = j)
      (h8 : z 8 = src (t*n+u)) : Yields n w ready z (slot src h (nest h (t*n+u)) b j) :=
    .pre (.add (show 1 < 2^w by omega)) (.pre (.add hw)
      (seek_yields src _ _ hj hf (h0.trans e) rfl h4 h7 h8))
  have pin : src (t*n+u) = if t = 0 then u else b - n * slots h + (slots h - 1) := wire h t hu
  rw [Cursor.walk_slot]
  change Yields n w body s (slot src h (nest h (t*n+u)) b j)
  by_cases ht0 : t = 0
  · rw [ite_eq_left ht0] at pin
    exact .pre (.no (show t ≤ 0 by omega) (.seq (.set 8 (Nat.lt_trans hu hn)) .sub))
      (last _ rfl rfl rfl pin.symm)
  · rw [ite_eq_right ht0] at pin
    have cap := slack n
    have hit : b+j < (family n).size := (layout n).base_lt ht hu hj
    have ge : n*slots h ≤ b := by
      have := Nat.le_mul_of_pos_left (n * slots h) (show 0 < t by omega)
      change n*slots h ≤ n + t*(n*slots h) + u*slots h
      omega
    have := Nat.le_mul_of_pos_left (slots h) (Nat.zero_lt_of_lt hu)
    have fit : b - slots h * n + (slots h-1) < 2^w := by
      rw [Nat.mul_comm _ n]
      change (family n).size < 2^w at cap
      omega
    have mul := Recipes.mul_runs (n := n) (w := w) (s := s) 6 5 (.reg 4) .param
      (by decide) (by intro a; cases a) (by intro a; cases a) hn
      (show slots h*n < 2^w by rwa [Nat.mul_comm])
    refine .pre (.yes (show 0 < t by omega) (.seq mul (.seq .sub (.seq .sub (.add fit)))))
      (last _ rfl rfl rfl ?_)
    change b - slots h * n + (slots h - 1) = src (t*n+u)
    rw [pin, Nat.mul_comm _ n]

def program := Decode.program (d := 0) load body
def gen := program.gen 0

/-- One fixed machine for `n` layers, `n` lanes and height `rounds n`,
    including all input gates and every inner copy of a NOT. -/
theorem uniform : LogUniform gen family 6 55 :=
  Decode.uniform (d := 0) (f := layout) (levels := id) (e := 6) (load := load) (body := body)
    (by decide) (fun n => valid _ _ _) gates
    (fun n i _ => ⟨loaded n i, load_runs n i, header n i, localWalk n i⟩)

#print axioms localWalk
#print axioms uniform

end CCV.Registers.Neg
