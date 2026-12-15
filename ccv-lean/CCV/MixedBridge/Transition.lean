import CCV.MixedSeries.Backscale
import CCV.MixedTensor.Main
import CCV.Congruence.Storage
import CCV.Sharing.Address
import CCV.Sharing.Rules

namespace CCV.MixedBridge
open Spin Spin.Coordinates Slots MixedTensor
open MixedSeries (System Fraction Presents Represents)
open Series (Seq IVec rs)

variable {k i c P L g : Nat} {hn : 3 ≤ k+1} {r D e : Rat}
  {nodes : List (Mix.Node (k+1))} {y : Nat → Data k} {R : System Fraction}

def lane (k i c : Nat) := i*(k+1)+c

theorem lane_lt (hi : i < P) (hc : c < k+1) : lane k i c < P*(k+1) :=
  Sharing.lane_bound hi hc

def constant (y : Nat → Data k) (p : Nat) :=
  coord (decode (y (p/(k+1)))) (p%(k+1))

theorem constant_at (y : Nat → Data k) (i : Nat) (hc : c < k+1) :
    constant y (lane k i c) = coord (decode (y i)) c := by
  obtain ⟨a,b⟩ := Sharing.lane_unpack i hc
  rw [constant,lane,a,b]

def old (b : Nat) (y : Nat → Data k) : IVec := fun p => Series.encode b (constant y p)

def OnGrid (b p : Nat) (y : Nat → Data k) :=
  ∀ i, i < p → Congruence.OnGrid b (decode (y i))

theorem old_exact {b p : Nat} (h : OnGrid b p y) (hi : i < p) (hc : c < k+1) :
    Represents ⟨old b y (lane k i c),2^b⟩ (constant y (lane k i c)) := by
  have hg : Series.Grid b (constant y (lane k i c)) := by
    rw [constant_at y i hc]
    cases c with
    | zero => exact (h i hi).1
    | succ j =>
      rw [coord,dite_eq_left (Nat.lt_of_succ_lt_succ hc)]
      exact (h i hi).2 _
  refine ⟨Nat.two_pow_pos b, ?_⟩
  change _ * ((2^b : Nat) : Rat) = (Series.encode _ _ : Rat)
  rw [Rat.natCast_pow,Rat.natCast_ofNat,hg.cast_encode]

theorem eval_coordinate (C : Nat → Mat (k+1)) (c L : Nat) :
    coord (Spin.eval C (L+1)) c = coord (C 0) c +
      rs L (fun t => (1/8 : Rat)^(t+1) * coord (C (t+1)) c) := by
  induction L with
  | zero =>
    have hz : coord (scalar 0 : Mat (k+1)) c = 0 := by
      cases c with
      | zero => rfl
      | succ _ => simp [coord,scalar]
    rw [eval, eval, coord_add, coord_scl, Rat.pow_zero, Rat.one_mul, hz, Rat.zero_add,
      Series.rs_zero, Rat.add_zero]
  | succ l ih => rw [eval,coord_add,coord_scl,ih,Series.rs_succ,Rat.add_assoc]

theorem atEighth_eq (H : Mix.Stage hn r nodes y L g D e) (hp : nodes.length ≤ P)
    (hi : i < nodes.length) (hc : c < k+1) :
    MixedSeries.atEighth (P*(k+1)) L (flat P nodes.length (Mix.tables hn r nodes y L))
      (lane k i c) (constant y (lane k i c)) = coord (Mix.tables hn r nodes y L i).value c := by
  rw [Table.value, eval_coordinate, Mix.saved hn r y L H.topo hi, constant_at y i hc,
    MixedSeries.atEighth]
  apply congrArg (_ + ·)
  apply Series.rs_congr; intro t _
  rw [lane, ← Nat.add_assoc, ← start, flat_at _ hi hp hc]

def codes (m L g : Nat) (R : System Fraction) (v : IVec) : IVec :=
  let n := L*m
  MixedSeries.advance m L (MixedSeries.common n R) g
    (MixedSeries.solve m n (MixedSeries.integer m n R)) v

def unpack (g : Nat) (v : IVec) (k i : Nat) : Data k :=
  (Grid.decode g (v (lane k i 0)), fun j => Grid.decode g (v (lane k i (j.val+1))))

def evaluate (P L g count k : Nat) (R : System Fraction) (v : IVec) (i : Nat) : Data k :=
  if i < count then unpack g (codes (P*(k+1)) L g R v) k i else (0,fun _ => 0)

variable {v : IVec}

theorem code_eq (H : Mix.Stage hn r nodes y L g D e) (hP : 0 < P) (hp : nodes.length ≤ P)
    (hR : Presents (L*(P*(k+1))) R (system hn r nodes y P))
    (hi : i < nodes.length) (hc : c < k+1)
    (hv : Represents ⟨v (lane k i c),g⟩ (constant y (lane k i c))) :
    codes (P*(k+1)) L g R v (lane k i c) =
      Grid.code g (coord (Mix.tables hn r nodes y L i).value c) := by
  obtain ⟨ho,hx⟩ := stage H hP hp
  rw [codes,MixedSeries.advance_eq hR ho hx (lane_lt (Nat.lt_of_lt_of_le hi hp) hc) hv,
    atEighth_eq H hp hi hc]

theorem evaluate_row (H : Mix.Stage hn r nodes y L g D e) (hP : 0 < P) (hp : nodes.length ≤ P)
    (hR : Presents (L*(P*(k+1))) R (system hn r nodes y P)) (hi : i < nodes.length)
    (hv : ∀ c, c < k+1 → Represents ⟨v (lane k i c),g⟩ (constant y (lane k i c))) :
    evaluate P L g nodes.length k R v i = Mix.advance hn r nodes y L g i := by
  have he (c : Nat) (hc : c < k+1) := code_eq H hP hp hR hi hc (hv c hc)
  rw [evaluate,ite_eq_left hi,unpack,Mix.advance,Table.next]
  refine Prod.ext ?_ (funext fun j => ?_)
  · exact congrArg (Grid.decode g) (he 0 (Nat.succ_pos k))
  · change Grid.decode g (codes (P*(k+1)) L g R v (lane k i (j.val+1))) =
      (Grid.rounded g (Mix.tables hn r nodes y L i).value).z j.castSucc
    rw [Grid.rounded_coord _ _ _ j.isLt,he _ (Nat.succ_lt_succ j.isLt),coord,dite_eq_left j.isLt]

private theorem grid_zero (g : Nat) : Grid.decode g (Grid.code g 0) = 0 := by
  have hn : Grid.code g 0 = 0 := by
    simp [Grid.code, Words.roundGrid, Words.roundNat]
  rw [hn, Grid.decode, Rat.intCast_zero, Rat.div_def, Rat.zero_mul]

theorem empty_row (hn : 3 ≤ k+1) (r : Rat) (y : Nat → Data k) (L g : Nat)
    (hi : ¬ i < nodes.length) : Mix.advance hn r nodes y L g i = (0,fun _ => 0) := by
  let a : Table L k := fun _ => encode (scalar 0)
  have zero (j : Nat) : a.coeff j = scalar 0 := by
    by_cases h : j ≤ L
    · rw [Table.coeff_in a h]
      exact recover (centered_scalar 0)
    · rw [Table.coeff, dite_eq_right h]
  have ev (j : Nat) : Spin.eval a.coeff j = scalar 0 := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [eval,ih,zero]
      apply Mat.ext
      · simp [add,scl,scalar,Rat.zero_add]
      · intro c; simp [add,scl,scalar,Four.plus,Four.scale,Rat.zero_add]
  have e : Mix.tables hn r nodes y L i = a := by rw [Mix.tables,Mix.sweep,dite_eq_right hi]
  rw [Mix.advance,e,Table.next,Table.value,ev]
  refine Prod.ext (grid_zero g) (funext fun j => ?_)
  change (Grid.rounded g (scalar 0 : Mat (k+1))).z j.castSucc = 0
  rw [Grid.rounded_coord _ _ _ j.isLt]
  exact grid_zero g

theorem evaluate_eq (H : Mix.Stage hn r nodes y L g D e) (hP : 0 < P) (hp : nodes.length ≤ P)
    (hR : Presents (L*(P*(k+1))) R (system hn r nodes y P))
    (hv : ∀ i, i < nodes.length → ∀ c, c < k+1 →
      Represents ⟨v (lane k i c),g⟩ (constant y (lane k i c))) :
    evaluate P L g nodes.length k R v = Mix.advance hn r nodes y L g := by
  funext i
  by_cases hi : i < nodes.length
  · exact evaluate_row H hP hp hR hi (hv _ hi)
  · rw [empty_row hn r y L g hi,evaluate,ite_eq_right hi]

/-- Only the nonconstant coefficients, backscaling, and rounding have
    been replaced here. Raw coefficient construction is a separate step. -/
def transition (hn : 3 ≤ k+1) (r : Rat) (nodes : List (Mix.Node (k+1)))
    (y : Nat → Data k) (P L b : Nat) :=
  evaluate P L (2^b) nodes.length k (MixedSeries.present (system hn r nodes y P)) (old b y)

theorem transition_eq {b : Nat} (H : Mix.Stage hn r nodes y L (2^b) D e)
    (hP : 0 < P) (hp : nodes.length ≤ P) (hg : OnGrid b nodes.length y) :
    transition hn r nodes y P L b = Mix.advance hn r nodes y L (2^b) :=
  evaluate_eq H hP hp (MixedSeries.present_eq _ _) (fun _ hi _ hc => old_exact hg hi hc)

#print axioms old_exact
#print axioms atEighth_eq
#print axioms code_eq
#print axioms evaluate_row
#print axioms evaluate_eq
#print axioms transition_eq

end CCV.MixedBridge
