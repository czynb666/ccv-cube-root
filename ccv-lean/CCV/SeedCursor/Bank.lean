import CCV.SeedCursor.Array

namespace CCV.SeedCursor
open BuildCursor

variable {z i : Nat} (A : MixedCursor.Arithmetic) (m P k : E)

private theorem laneRoot_add (s w h b d j : Nat) :
    MixedBoot.laneRoot s w h b j + d = MixedBoot.laneRoot s w h (b+d) j := by
  simp only [MixedBoot.laneRoot, Sharing.gridRoot, Sharing.root]
  omega

/-- The bit number lives under a bus binder. Query the first lane at the
    remainder and translate its address by the quotient times the pitch. -/
def outputs (P w n b : E) (x : Wire) : Wire :=
  .iteLt P.wk 1 b.wk (rewire x (.var 0 % w.wk) + .var 0 / w.wk * n.wk)

theorem outputs_ok (hn : 3 ≤ val z i k+1) (b : E) :
    BusOK z i (outputs P (Layout.wide P k) (pitch A m P k) b ((array A m P k b).out 0))
      (MixedBoot.bankB hn (val z i m) (val z i P) id (val z i b)).out := by
  let w := Layout.wide P k
  let n := pitch A m P k
  let x := (array A m P k b).out 0
  have ha := (array_models A m P k hn b).out 0
  have hm : BusOK z i (.var 0 % w.wk) (fun j => j % val z i w) :=
    fun j => congrArg (j % ·) (wk z i j w)
  intro j
  rw [MixedBoot.bank_root, MixedBoot.bankRoot]
  change (if wireVal z i P.wk j < 1 then wireVal z i b.wk j else
    wireVal z i (rewire x (.var 0 % w.wk)) j + j / wireVal z i w.wk j * wireVal z i n.wk j) = _
  simp only [wk, Nat.lt_one_iff]
  rw [ha.rewire hm j]
  simp only [MixedBoot.array_root,
    show val z i 0 = 0 from rfl, Nat.zero_mul, Nat.add_zero,
    show val z i w = _ from Layout.wide_eq P k z i, show val z i n = _ from pitch_eq A m P k hn]
  split
  · rfl
  · exact laneRoot_add ..

def bank : Plan Wire := fun b =>
  let a := array A m P k b
  ⟨Layout.size m P k, outputs P (Layout.wide P k) (pitch A m P k) b (a.out 0),
    fun j r => dispatch P 1 (flat (.lit false) r) (a.emit j r)⟩

theorem bank_models (hn : 3 ≤ val z i k+1) :
    Models z i (BusOK z i) (bank A m P k)
      (MixedBoot.bankB hn (val z i m) (val z i P) id) := by
  intro b
  refine ⟨(Layout.size_eq m P k z i).trans (MixedBoot.bank_size hn _ _ _ _).symm,
    outputs_ok A m P k hn b, ?_⟩
  intro j r hi hj
  refine dispatch_spec (j := P) (n := 1) (l := flat (.lit false) r)
    (r := (array A m P k b).emit j r) ?_ ?_
  · intro hp
    have h0 : val z i P = 0 := Nat.lt_one_iff.mp hp
    rw [MixedBoot.bankB, ite_eq_left h0] at hj ⊢
    change val z i j < 1 at hj
    rw [Nat.lt_one_iff.mp hj]
    exact flat_spec (.lit false) hi
  · intro hp
    have h0 : val z i P ≠ 0 := Nat.ne_of_gt hp
    simp only [MixedBoot.bankB, ite_eq_right h0, Sharing.seqB, Sharing.pureB, Nat.add_zero] at hj ⊢
    rw [ite_eq_left hj]
    exact (array_models A m P k hn b).gate j r hi hj

#print axioms outputs_ok
#print axioms bank_models

end CCV.SeedCursor
