import CCV.IndexExpr.Syntax
import CCV.Registers.Recipes

namespace CCV.IndexExpr
open Registers

variable {d n w : Nat} {j a b : Fin d} {s : Bank d}

private theorem below {i j : Fin d} (h : i < j) : i ≠ j := by omega

/-- An open fragment may use the whole suffix starting at `j`. No scratch
    initialization or cleanup is required at a fragment boundary. -/
def Writes (n w : Nat) (code : Stmt d) (s : Bank d) (j : Fin d) (x : Nat) : Prop :=
  ∃ t, Runs n w code s t ∧ t j = x ∧ ∀ i, i < j → t i = s i

theorem Writes.load (j : Fin d) (x : Arg d) (h : x.val n s < 2^w) :
    Writes n w (.set j x) s j (x.val n s) :=
  ⟨_, Runs.set j h, put_at .., fun _ hi => put_away (below hi) ..⟩

/-- Static constants use one double-and-add per bit, even for large offsets. -/
def literal (j : Fin d) : Nat → Stmt d
  | 0 => .set j .zero
  | k+1 => .seq (literal j ((k+1)/2))
      (.add j (.reg j) (.reg j) (decide ((k+1)%2 = 1)))
termination_by m => m
decreasing_by omega

theorem literal_runs (j : Fin d) (m : Nat) (h : m < 2^w) : Writes n w (literal j m) s j m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    cases m with
    | zero => rw [literal]; exact Writes.load j .zero h
    | succ k =>
      rw [literal]
      obtain ⟨t, ht, hj, hp⟩ := ih ((k+1)/2) (by omega) (by omega)
      let c := decide ((k+1)%2 = 1)
      have he : t j + t j + c.toNat = k+1 := by
        by_cases hx : (k+1)%2 = 1 <;> simp [c, hx, hj] <;> omega
      refine ⟨_, .seq ht (.add ?_), ?_, ?_⟩
      · change t j + t j + c.toNat < 2^w
        rwa [he]
      · exact (put_at ..).trans he
      · exact fun i hi => (put_away (below hi) ..).trans (hp i hi)

/-- The left operand is overwritten, the right operand remains available
    while `mul` consumes its private copy of the left operand. -/
def Bin.code (op : Bin) (j a b : Fin d) : Stmt d := match op with
  | .add => .add j (.reg j) (.reg a) false
  | .sub => .sub j (.reg j) (.reg a) false
  | .mul => Recipes.mul j b (.reg a) (.reg j)
  | .div => Recipes.div j b (.reg j) (.reg a)
  | .mod => Recipes.mod j (.reg j) (.reg a)

theorem Bin.code_runs (op : Bin) (hja : j < a) (hab : a < b)
    (hj : s j < 2^w) (hx : op.eval (s j) (s a) < 2^w) :
    Writes n w (op.code j a b) s j (op.eval (s j) (s a)) := by
  have hjb : j < b := by omega
  have he : Arg.reg a ≠ .reg j := fun h => (below hja).symm (Arg.reg.inj h)
  have hf : Arg.reg a ≠ .reg b := fun h => below hab (Arg.reg.inj h)
  have hp (v : Nat) : ∀ i, i < j → put (put s b 0) j v i = s i := by
    intro i hi
    rw [put_away (below hi), put_away (show i ≠ b by omega)]
  cases op with
  | add => exact ⟨_, .add hx, put_at .., fun _ hi => put_away (below hi) ..⟩
  | sub => exact ⟨_, .sub, put_at .., fun _ hi => put_away (below hi) ..⟩
  | mul =>
    change s j * s a < 2^w at hx
    rw [Nat.mul_comm] at hx
    exact ⟨_, Recipes.mul_runs j b (.reg a) (.reg j) (below hjb) he hf hj hx,
      (put_at ..).trans (Nat.mul_comm _ _), hp _⟩
  | div => exact ⟨_, Recipes.div_runs j b (.reg j) (.reg a) (below hjb) he hf hj,
      put_at .., hp _⟩
  | mod => exact ⟨_, Recipes.mod_runs j (.reg j) (.reg a) he hj, put_at ..,
      fun _ hi => put_away (below hi) ..⟩

#print axioms literal_runs
#print axioms Bin.code_runs

end CCV.IndexExpr
