import CCV.BuildCursor.Products
import CCV.SeriesDag.Laws
import CCV.IndexExpr.Formula

namespace CCV.BuildCursor
open Sharing IndexExpr

variable {z i H t : Nat} {P T : E} {x y : Wire} {X Y : Bus} {f g : Rows} {F G : Nat → Bus}

def signPad (w a : E) (x : Wire) : Wire :=
  .iteLt w.wk 1 a.wk (rewire x (.iteLt (.var 0) (w.wk-1) (.var 0) (w.wk-1)))

theorem signPad_ok (w a : E) (hx : BusOK z i x X) :
    BusOK z i (signPad w a x) (signWire (val z i w) (val z i a) X) := by
  have ht : BusOK z i (.iteLt (.var 0) (w.wk-1) (.var 0) (w.wk-1))
      (fun j => min j (val z i w-1)) := by
    intro j
    change (if j < wireVal z i w.wk j-1 then j else wireVal z i w.wk j-1) = min j (val z i w-1)
    rw [wk]; split <;> omega
  intro j
  change (if wireVal z i w.wk j < 1 then wireVal z i a.wk j else
    wireVal z i (rewire x (.iteLt (.var 0) (w.wk-1) (.var 0) (w.wk-1))) j) = _
  simp only [wk, hx.rewire ht j, Nat.lt_one_iff, signWire]

def signedMul (P w : E) (x y : Wire) : Plan Wire :=
  chain (partials (2*w) (signPad w 0 x) (signPad w 0 y)) (sumTree P P (2*w) (2*w))

theorem signedMul_models (w : E) (hp : val z i P = 2^H) (hx : BusOK z i x X) (hy : BusOK z i y Y) :
    Models z i (BusOK z i) (signedMul P w x y) (sMulWordB H (val z i w) X Y) := by
  unfold signedMul sMulWordB
  exact (partials_models (2*w) (signPad_ok w 0 hx) (signPad_ok w 0 hy)).chain
    fun _ _ hr => sumTree_models (2*w) (2*w) hp hp hr

def signedSize (P w : E) := 2*w*(1+2*w) + sumSize P P (2*w)

theorem signedSize_eq (w : E) (hp : val z i P = 2^H) :
    val z i (signedSize P w) = sMulWordN H (val z i w) :=
  congrArg (2*val z i w * shiftedPartialN (2*val z i w) + ·) (sumSize_eq (2*w) hp hp)

def signedSum (P T t w n : E) (f : Rows) : Plan Wire :=
  chain (literal false) fun a => (adder P (w+t)).tree T n a.wk (fun k => signPad w a (f k))

theorem signedSum_models (t' w n : E) (hp : val z i P = 2^H) (ht : val z i T = 2^t)
    (het : val z i t' = t) (hf : RowsOK z i f F) :
    Models z i (BusOK z i) (signedSum P T t' w n f) (sSumWideB H t (val z i w) (val z i n) F) := by
  unfold signedSum sSumWideB
  refine (literal_models z i false).chain ?_
  intro a A ha
  rw [← het, ← show val z i a = A from ha]
  exact (adder_law (w+t') hp).tree (ht.trans (congrArg (2^·) het.symm)) n
    (fun _ => wk ..) (fun k => signPad_ok w a (hf k))

def signedDot (P T t w n : E) (f g : Rows) : Plan Wire :=
  chain (tabulate n (signedSize P w) fun k => signedMul P w (f k) (g k))
    (signedSum P T t (2*w) n)

theorem signedDot_models (t' w n : E) (hp : val z i P = 2^H) (ht : val z i T = 2^t)
    (het : val z i t' = t) (hf : RowsOK z i f F) (hg : RowsOK z i g G) :
    Models z i (BusOK z i) (signedDot P T t' w n f g) (sDotWordB H t (val z i w) (val z i n) F G) := by
  unfold signedDot sDotWordB
  rw [← signedSize_eq w hp]
  refine Models.chain (R := RowsOK z i) ?_ (fun _ _ hs => signedSum_models t' (2*w) n hp ht het hs)
  exact tabulate_models (fun k => signedMul_models w hp (hf k) (hg k))
    (fun _ _ _ => (sMulWordB_size ..).trans (signedSize_eq w hp).symm)

/-- Least power of two covering `n`, including the empty and singleton cases. -/
def cover (n : E) : E := (Level.ceil (.ofExpr n)).pow

theorem cover_eq (z i : Nat) (n : E) : val z i (cover n) = 2^Series.rounds (val z i n) :=
  (Level.ceil (.ofExpr n)).spec z (arg i)

def zsum (w n : E) := sumTree (cover w) (cover n) w n

theorem zsum_models (w n : E) (hf : RowsOK z i f F) :
    Models z i (BusOK z i) (zsum w n f) (SeriesDag.zsumB (val z i w) (val z i n) F) :=
  sumTree_models w n (cover_eq z i w) (cover_eq z i n) hf

def zdot (w n : E) :=
  let t := IndexExpr.Rows.rounds n
  signedDot (cover (2*w+t)) (cover n) t w n

theorem zdot_models (w n : E) (hf : RowsOK z i f F) (hg : RowsOK z i g G) :
    Models z i (BusOK z i) (zdot w n f g) (SeriesDag.zdotB (val z i w) (val z i n) F G) := by
  let e := IndexExpr.Rows.rounds n
  have he : val z i e = Series.rounds (val z i n) := IndexExpr.Rows.eval_rounds n z (arg i)
  have cap : val z i (cover (2*w+e)) = 2^SeriesDag.dotH (val z i w) (val z i n) := by
    rw [cover_eq]
    change 2^Series.rounds (2*val z i w+val z i e) = _
    rw [he]; rfl
  exact signedDot_models e w n cap (cover_eq z i n) he hf hg

#print axioms signedMul_models
#print axioms signedSum_models
#print axioms signedDot_models
#print axioms zsum_models
#print axioms zdot_models

end CCV.BuildCursor
