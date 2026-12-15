import CCV.StageCursor.Seek
import CCV.StageCursor.Operators

namespace CCV.StageCursor
open BuildCursor IndexExpr SeriesDag.Dynamic

private def pick (exp : Bool) (r : Sharing.Bus × Sharing.Bus) := if exp then r.2 else r.1

private def updated {v : Nat} (m B j b u t : Form v) (exp : Bool) : Form v :=
  let W := B*3 + B*B*m + 1
  let w := B.greatest W
  let quotient := Sizes.times (.bits (2*w)) w + Sizes.divide (B+W+1)
  let a := b + Sizes.rates m B j + Sizes.seriesCost B m + Sizes.wires W + u*Sizes.update B W j + 1 + quotient
  let stride := Sizes.carry (.bits ((2*(j+1)).log + 1))
  let mant := a + Sizes.choose B + t*15 + (15-1)
  let exponent := a + (Sizes.choose B + Sizes.choose B) + 7 + t*stride + (stride-1)
  Form.named (fun z s => pick exp (laneRoot (m.val z s) (B.val z s) (j.val z s) (b.val z s)
    (u.val z s)) (t.val z s)) (if exp then exponent else mant) (by intro z s; cases exp <;> rfl)

private def address (m B b h u : E) (exp : Bool) : Wire :=
  let j := h-1
  let a := b+offset m B j
  .iteLt h.wk 1 ((if exp then b.wk+B.wk else b.wk) + .var 0)
    (updated (.ofExpr m.wk) (.ofExpr B.wk) (.ofExpr j.wk) (.ofExpr a.wk) (.ofExpr u.wk) .index exp).term

private theorem init_bit (B b u t : Nat) (e : Bool) :
    (if e then b+B else b) + t = pick e ((Mantissa.startB B b).out u) t := by
  cases e <;> simp [pick,Mantissa.startB,Sharing.seqB,Sharing.pureB,Sharing.unitB,Sharing.zeroB,
    Sharing.patches,Sharing.parB,Sharing.patch,Sharing.root,Sharing.slots]

private theorem address_ok (z i : Nat) (m B b h u : E) (exp : Bool) :
    BusOK z i (address m B b h u exp)
      (pick exp (bankAt (val z i m) (val z i B) (val z i b) (val z i h) (val z i u))) := by
  intro t
  let j := h-1
  let a := b+offset m B j
  let f := updated (.ofExpr m.wk) (.ofExpr B.wk) (.ofExpr j.wk) (.ofExpr a.wk) (.ofExpr u.wk)
    .index exp
  change (if wireVal z i h.wk t < 1 then wireVal z i (if exp then b.wk+B.wk else b.wk) t + t
    else wireVal z i f.term t) = _
  rw [wk,bankAt]
  split
  · rw [← init_bit]
    cases exp
    · exact congrArg (· + t) (wk z i t b)
    · change wireVal z i b.wk t + wireVal z i B.wk t + t = _
      rw [wk,wk,ite_eq_left rfl]
  · refine (f.spec z (push t (arg i))).trans ?_
    change pick exp (laneRoot (wireVal z i m.wk t) (wireVal z i B.wk t) (wireVal z i j.wk t)
      (wireVal z i a.wk t) (wireVal z i u.wk t)) t = _
    have ha : val z i a = val z i b + iterateN (val z i m) (val z i B) (val z i j) :=
      congrArg (val z i b + ·) (eval_offset m B j z (arg i))
    rw [wk,wk,wk,wk,wk,ha]
    rfl

def bank (m B b h : E) : State := fun u => (address m B b h u false, address m B b h u true)

theorem bank_ok (z i : Nat) (m B b h : E) :
    StateOK z i (bank m B b h) (bankAt (val z i m) (val z i B) (val z i b) (val z i h)) :=
  fun u => ⟨address_ok z i m B b h u false,address_ok z i m B b h u true⟩

def initial (A : Alu) (B : E) : Plan State :=
  chain (A.unit B (B-1)) fun n => chain (A.zero 1) fun e => skip (fun _ => (n,e))

theorem initial_models (A : Alu) (z i : Nat) (B : E) :
    Models z i (StateOK z i) (initial A B) (Mantissa.startB (val z i B)) := by
  apply (A.unit_models B (B-1)).chain
  intro x X hx
  apply (A.zero_models 1).chain
  intro y Y hy
  exact skip_models fun _ => ⟨hx,hy⟩

def step (F : Mant) (G : Engine) (m B j : E) (p : Masks) (s : State) : Plan State :=
  chain (F.rates m B j p s) fun q => chain (G.eval B m p q) (F.advance m B j s)

theorem step_models (F : Mant) (G : Engine) {z i : Nat} (m B j : E) {p P s S}
    (hp : MasksOK z i p P) (hs : StateOK z i s S) :
    Models z i (StateOK z i) (step F G m B j p s) (stepB (val z i m) (val z i B) (val z i j) P S) := by
  apply (F.rates_models m B j hp hs).chain
  intro q Q hq
  apply (G.models B m hp hq).chain
  exact fun _ _ hu => F.advance_models m B j hs hu

#print axioms bank_ok
#print axioms initial_models
#print axioms step_models

end CCV.StageCursor
