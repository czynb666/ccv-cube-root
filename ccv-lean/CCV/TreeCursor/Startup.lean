import CCV.TreeCursor.Uniform

namespace CCV.TreeCursor.Patch
open Registers Replay Sharing IndexExpr Generator

variable (p : Patch) (addr : Expr 1) (r : Nat)

def wordSize (n : Nat) := max (addr.pin.exponent r) (p.exponent r) * sizeBits n

def work (n D : Nat) :=
  let w := p.wordSize addr r n
  max (addr.pin.regs*w+1) (w+(p.machine.regs*w+1)+4*D)

/-- Compile the logical-to-physical startup query at the same width as all
    subsequent gate queries. `D` bounds only the requested root's depth. -/
theorem evaluate {d : Dag} {n i u D : Nat} (xs : List Bool)
    (hg : d.size ≤ (n+2)^r) (hx : d.inputs ≤ (n+2)^r)
    (spec : ∀ j, j < d.size → p.Matches n j (d.gate j))
    (hi : i < (n+2)^r) (ha : addr.eval n (arg i) = u) (hu : u < d.size) (hd : d.depth u ≤ D) :
    let w := p.wordSize addr r n
    let s := Boot.start addr.pin.gen p.gen (parameter n) (word w i)
    let B := p.work addr r n D
    ∃ t, Run.iter (Boot.next (parameter n) xs) s t = some (.eval (final p.gen (word w u) (d.eval xs u))) ∧
      Run.peak (Boot.next (parameter n) xs) Boot.live s t ≤ B ∧
      Boot.workspace (parameter n) xs s t ≤ 9*B+16 := by
  let k := max (addr.pin.exponent r) (p.exponent r)
  let w := k * sizeBits n
  have ka : addr.pin.exponent r ≤ k := Nat.le_max_left ..
  have kp : p.exponent r ≤ k := Nat.le_max_right ..
  have hn : n < 2^w := param_fits n (Nat.lt_of_lt_of_le (p.pos_exponent r) kp)
  have fit : (n+2)^r ≤ 2^w := Expr.fit_degree n (Nat.le_trans (p.le_exponent r) kp)
  have load : Yields n w addr.pin.query (start addr.pin.src i) (.inp u) := by
    rw [← ha]
    exact addr.pin.at_id r ka hi
  have impl : Implements p.gen (parameter n) d w (p.machine.regs*w+1) := by
    apply Query.implements (a := p.machine.query) (j := p.machine.src)
      (Nat.le_trans hg fit) (Nat.le_trans hx fit)
    · rwa [parameter_value]
    intro j hj
    rw [parameter_value]
    exact (spec j hj).yields (Nat.lt_of_lt_of_le hj hg) kp
  have boot := load.root_run (Nat.lt_of_lt_of_le hi fit) hn (Nat.le_refl _)
  exact Boot.evaluate boot impl xs hu (Nat.le_max_left ..)
    (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4 hd) _) (Nat.le_max_right ..))

#print axioms evaluate

end CCV.TreeCursor.Patch
