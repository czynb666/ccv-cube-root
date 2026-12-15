import CCV.InverseCursor.Base
import CCV.BuildCursor.Series
import CCV.EngineCursor.Literal

namespace CCV.InverseCursor
open BuildCursor MixedCursor IndexExpr
open StageCursor (Cols ColsOK)
open MixedCoefficients.Ports (unitB pairB loadB basisB loadN load_size)

set_option autoImplicit false

namespace Grid

variable {z i : Nat}

def unit (B : E) (bit : Bool) : Plan Fraction :=
  let w := B+2
  chain (if bit then EngineCursor.Literal.one w else EngineCursor.Literal.zero w) fun num =>
  chain (EngineCursor.Literal.one w) fun den => skip ⟨num,den⟩

theorem unit_models (B : E) (bit : Bool) :
    Models z i (FractionOK z i) (unit B bit) (unitB (val z i B) bit) := by
  have h : Models z i (BusOK z i)
      (if bit then EngineCursor.Literal.one (B+2) else EngineCursor.Literal.zero (B+2))
      (SeriesDag.zlitB (val z i B+2) bit.toNat) := by
    cases bit
    · exact EngineCursor.Literal.zero_models (B+2)
    · exact EngineCursor.Literal.one_models (B+2)
  dsimp only [unit, unitB, pairB]
  exact h.chain fun _ _ hn => (EngineCursor.Literal.one_models (B+2)).chain fun _ _ hd =>
    skip_models ⟨hn,hd⟩

variable (a : StageCursor.Alu) (f : Fractions)

/-- The scalar and the free coordinates are aliases. Only the missing
    coordinate needs a sum and a negation. -/
def load (B W k : E) (zero : Fraction) (den : Wire) (x : Cols) : Plan Mat :=
  let col := fun j => signPad W 0 (x j)
  chain (a.zsum (B+2) k fun t => col (t+1)) fun sum =>
  chain (f.neg B zero ⟨sum,den⟩) fun last =>
  skip ⟨⟨col 0,den⟩, fun t => ⟨switch t k (col (t+1)) last.num, switch t k den last.den⟩⟩

theorem load_models (B W k : E) {u U d D x X} (hu : FractionOK z i u U)
    (hd : BusOK z i d D) (hx : ColsOK z i x X) :
    Models z i (MatOK z i) (load a f B W k u d x)
      (loadB (val z i B) (val z i W) (val z i k) U D X) := by
  dsimp only [load, loadB]
  refine Models.chain (R := BusOK z i) (a.zsum_models (B+2) k ?_) ?_
  · exact fun t => signPad_ok W 0 (hx (t+1))
  intro sum S hs
  refine Models.chain (R := FractionOK z i) (f.neg_models B hu ?_) ?_
  · exact ⟨hs,hd⟩
  intro last L hl
  refine skip_models ⟨⟨signPad_ok W 0 (hx 0),hd⟩,?_⟩
  intro t j hj
  dsimp only
  rw [← hj]
  constructor
  · rw [apply_ite MixedClear.Port.num]
    exact switch_ok t k (signPad_ok W 0 (hx (t+1))) hl.num
  · rw [apply_ite MixedClear.Port.den]
    exact switch_ok t k hd hl.den

def basis (B k : E) (zero one : Fraction) (c : E) : Plan Mat :=
  load a f B (B+2) k zero one.den fun t => EngineCursor.pickEq c t one.num zero.num

theorem basis_models (B k : E) {u U v V} (hu : FractionOK z i u U)
    (hv : FractionOK z i v V) (c : E) :
    Models z i (MatOK z i) (basis a f B k u v c)
      (basisB (val z i B) (val z i k) (val z i c) U V) := by
  unfold basis basisB
  exact load_models a f B (B+2) k hu hv.den fun t => EngineCursor.pickEq_ok c t hv.num hu.num

private def stride (B k : E) : Form 1 :=
  let b := Form.ofExpr B
  Sizes.zsum (b+2) (.ofExpr k) + MixedRoots.Coeff.neg b

private theorem val_stride (z i : Nat) (B k : E) :
    val z i (stride B k).term = loadN (val z i B) (val z i k) :=
  (stride B k).spec z (arg i)

/-- `parB` also returns outputs at unallocated indices, so the column
    relation uses the unrestricted `basis_models` above. -/
private theorem bases_models (B k : E) {u U v V} (hu : FractionOK z i u U)
    (hv : FractionOK z i v V) :
    Models z i (Table z i (MatOK z i))
      (tabulate (k+1) (stride B k).term (basis a f B k u v))
      (Sharing.parB (val z i k+1) (loadN (val z i B) (val z i k))
        (fun c => basisB (val z i B) (val z i k) c U V)) := by
  rw [← val_stride z i B k]
  refine tabulate_models (basis_models a f B k hu hv) ?_
  intro c _ b
  rw [basisB, load_size, val_stride]

def grid (B W k p : E) (x : Cols) : Plan Inputs :=
  chain (unit B false) fun zero =>
  chain (unit B true) fun one =>
  chain (a.unit (B+2) p) fun den =>
  chain (load a f B W k zero den x) fun parent =>
  chain (tabulate (k+1) (stride B k).term (basis a f B k zero one)) fun cols =>
  skip ⟨zero,parent,cols⟩

theorem grid_models (B W k p : E) {x X} (hx : ColsOK z i x X) :
    Models z i (InputsOK z i) (grid a f B W k p x)
      (MixedKernel.gridB (val z i B) (val z i W) (val z i k) (val z i p) X) := by
  unfold grid MixedKernel.gridB
  refine (unit_models B false).chain fun _ _ hu => ?_
  refine (unit_models B true).chain fun _ _ hv => ?_
  refine (a.unit_models (B+2) p).chain fun _ _ hd => ?_
  refine (load_models a f B W k hu hd hx).chain fun _ _ hp => ?_
  exact (bases_models a f B k hu hv).chain fun _ _ hb => skip_models ⟨hu,hp,hb⟩

#print axioms unit_models
#print axioms load_models
#print axioms basis_models
#print axioms grid_models

end Grid

def grids (a : StageCursor.Alu) (f : MixedCursor.Fractions) : Grids where
  grid := Grid.grid a f
  grid_models := Grid.grid_models a f

#print axioms grids

end CCV.InverseCursor
