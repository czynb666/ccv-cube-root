import CCV.Sharing.Grid
import CCV.Sharing.Div
import CCV.Sharing.Costs

namespace CCV.Sharing
open Words Words.Bits Replay

theorem Poly.conditionalNegation {w : Nat → Nat} (hw : Poly w) : Poly (fun i => negateN (w i)) :=
  hw.resized.add ((hw.minus hw.bits).add hw.selects)

theorem Poly.gridCost {w : Nat → Nat} (hw : Poly w) : Poly (fun i => gridTwosN (w i)) := by
  have hu : Poly (fun i => unpackN (w i)) := by
    apply ((Poly.const 1).add hw.conditionalNegation).of_le
    intro i
    unfold unpackN
    split <;> omega
  have hd := hw.twice
  have hp := hd.add (Poly.const 1)
  have g := (hw.product hd.bits hd.bits).add (hd.resized.add hd.rounding)
  exact hu.add (g.add (hp.resized.add hp.conditionalNegation))

theorem Poly.gridDag {w : Nat → Nat} {D : Nat → Dag} (hw : Poly w)
    (hs : Poly (fun i => (D i).size)) (x y g : Nat → Bus) :
    Poly (fun i => (compile (D i) (gridTwosB (w i) (x i) (y i) (g i))).size) := by
  simp only [compile, extend_size, gridTwosB_size]
  exact hs.add hw.gridCost

private theorem rounds_le {n m : Nat} (h : n ≤ m) : rounds n ≤ rounds m := by
  by_cases hn : n = 0
  · subst n; exact Nat.succ_le_succ (Nat.zero_le _)
  exact Nat.succ_le_succ (Nat.le_of_lt_succ ((Nat.log2_lt hn).mpr
    (Nat.lt_of_le_of_lt h Nat.lt_log2_self)))

theorem gridTwosD_cubic (w : Nat) : gridTwosD w ≤ 620 * rounds (2*w+1) ^ 3 := by
  let r := rounds (2*w+1)
  have h1 : rounds w ≤ r := rounds_le (by omega)
  have h2 : rounds (2*w) ≤ r := rounds_le (Nat.le_succ _)
  have hr : 0 < r := Nat.succ_pos _
  have hsq := Nat.le_mul_of_pos_right r hr
  have hcub : r*r ≤ r^3 := by
    rw [Nat.pow_succ, Nat.pow_two]
    exact Nat.le_mul_of_pos_right _ hr
  have hn := Nat.le_trans (nearestD_cubic (2*w)) (Nat.mul_le_mul_left 576 (Nat.pow_le_pow_left h2 3))
  have hm := Nat.mul_le_mul h2 (show 2*rounds (2*w)+5 ≤ 7*r by omega)
  rw [Nat.mul_left_comm r 7] at hm
  dsimp only [r] at hr h1 h2 hsq hcub hn hm
  unfold gridTwosD unpackD gridD packD negateD timesD mulWordD sumTreeD
    addD subD unitD chooseD shiftedPartialD lowD
  omega

def signedAt (D : Dag) (xs : List Bool) (w : Nat) (a : Bus) :=
  sval (D.eval xs) w (fun j => .var (a j))

theorem Rep.signedAt_eq {D : Dag} {xs : List Bool} {ρ : Env} {b d w : Nat}
    {a : Bus} {x : Word} (h : Rep (dagTrace D xs) ρ b d w a x) :
    signedAt D xs w a = sval ρ w x := by
  cases w with
  | zero => rfl
  | succ w =>
    have ht := (h.take (Nat.le_succ w)).busValue_eq
    have hs : D.eval xs (a w) = (x w).eval ρ := (h w (Nat.lt_succ_self _)).eval
    unfold busValue at ht
    rw [signedAt, sval, sval, ht, Expr.eval, hs]

/-- A numerical statement on the actual old and extended DAGs. The denominator
    condition is needed only for the numerical conclusion, not compilation. -/
theorem compile_gridTwosB {D : Dag} {xs : List Bool} {w d : Nat} {x y g : Bus}
    (hx : DivBus D w d x) (hy : DivBus D w d y) (hg : DivBus D w d g)
    (hb : 0 < busValue D xs w y) :
    let p := gridTwosB w x y g
    let C := compile D p
    let out := gridRoot D.size w
    let a := signedAt D xs w x
    let den := busValue D xs w y
    let num := busValue D xs w g
    let q := signedAt C xs (2*w+1) out
    C.size = D.size + gridTwosN w ∧ Safe D.size (p D.size) ∧
      DivBus C (2*w+1) (d + 620 * rounds (2*w+1)^3) out ∧
      q = roundGrid a den num ((a * (num : Int)).natAbs / den) ∧
      2 * gridError a den num q ≤ den ∧
      ∀ z, gridError a den num q ≤ gridError a den num z ∧
        (gridError a den num q = gridError a den num z → z.natAbs ≤ q.natAbs) := by
  intro p C out a den num q
  have h := gridTwosB_spec ((hx.rep xs).extend (p D.size))
    ((hy.rep xs).extend (p D.size)) ((hg.rep xs).extend (p D.size))
  obtain ⟨sz,safe,_,r⟩ := compile_spec (d := D) (x := xs) (p := p) h
  have eq : (p D.size).out = out := funext (gridTwosB_root w x y g D.size)
  rw [eq] at r
  have he : q = roundGrid a den num ((a * (num : Int)).natAbs / den) :=
    r.signedAt_eq.trans (gridTwos_val (D.eval xs) (fun i => .var (x i)) (fun i => .var (g i)) hb)
  refine ⟨sz,safe,?_,he,?_,?_⟩
  · intro i hi
    exact ⟨Nat.lt_of_lt_of_le (r i hi).lt (Nat.le_of_eq sz.symm),
      Nat.le_trans (r i hi).depth (Nat.add_le_add_left (gridTwosD_cubic w) d)⟩
  · rw [he]; exact roundGrid_half hb rfl
  · rw [he]; exact roundGrid_optimal hb rfl

#print axioms Poly.gridDag
#print axioms gridTwosD_cubic
#print axioms Rep.signedAt_eq
#print axioms compile_gridTwosB

end CCV.Sharing
