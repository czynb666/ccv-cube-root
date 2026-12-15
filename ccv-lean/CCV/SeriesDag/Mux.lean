import CCV.SeriesDag.Program
import CCV.RowLayout.Format

namespace CCV.SeriesDag.Encoded
open Sharing Series Words RowLayout

/-- Variable 0 is the presence bit, then k address bits and M data bits. -/
def muxExpr (M : Nat) : Expr :=
  let k := rounds M
  .and (.var 0) (Encoding.anyTree M fun i =>
    .and (Encoding.eqBits 1 k i) (.var (1+k+i)))

def muxHeight (M : Nat) := rounds (rounds M) + 3 + rounds M

def muxWire (M : Nat) (address data : Bus) : Bus := fun j =>
  let k := 1+rounds M
  if j < k then address j else if j-k < M then data (j-k) else address 0

def muxB (M : Nat) (address data : Bus) := patch (muxHeight M) (muxExpr M) (muxWire M address data)
def muxN (M : Nat) := slots (muxHeight M)
def muxD (M : Nat) := muxHeight M + 1

theorem mux_depth (M : Nat) : (muxExpr M).depth ≤ muxHeight M := by
  let k := rounds M
  have h := Encoding.depth_anyTree_of_le (f := fun i =>
      Expr.and (Encoding.eqBits 1 k i) (.var (1+k+i))) (d := rounds k + 2) (rounds_cover M)
    (by
      intro i _
      have h := Encoding.depth_eqBits_of_le 1 k i (rounds_cover k)
      simp only [Expr.depth]
      omega)
  dsimp only [k] at h
  simp only [muxExpr, Expr.depth, muxHeight]
  omega

variable {v : Trace} {ρ : Env} {M b d : Nat} {addr data : Bus} {o : Option Nat} {f : Env}

private theorem mux_eval {x : Env} (h : readPort (rounds M) x = o)
    (hb : ∀ i, o = some i → i < M) (hf : ∀ i, i < M → x (1+rounds M+i) = f i) :
    (muxExpr M).eval x = (o.map f).getD false := by
  apply Bool.eq_iff_iff.mpr
  simp only [muxExpr, Expr.eval, Bool.and_eq_true, Encoding.eval_anyTree, Encoding.eval_eqBits]
  change x 0 = true ∧ (∃ i, i < M ∧ readField x (rounds M) 1 = i ∧ x (1+rounds M+i) = true) ↔ _
  rw [← h] at hb ⊢
  rw [readPort] at hb ⊢
  split
  · next t =>
    rw [ite_eq_left t] at hb
    have hi := hb _ rfl
    simp only [t, true_and, Option.map_some, Option.getD_some]
    exact ⟨fun ⟨i,hi',e,hx⟩ => by rw [e, ← hf i hi',hx],
      fun hy => ⟨_,hi,rfl,(hf _ hi).trans hy⟩⟩
  · next t => simp [t]

theorem mux_spec (ha : ∀ j, j < 1+rounds M → Bit v ρ b d (addr j) (.lit (optionBit j o)))
    (hd : ∀ i, i < M → Bit v ρ b d (data i) (.lit (f i))) (hb : ∀ i, o = some i → i < M) :
    Spec v b (muxB M addr data) (muxN M) (fun t =>
      Bit v ρ (b+muxN M) (d+muxD M) t (.lit ((o.map f).getD false))) := by
  let u := muxWire M addr data
  let x := v.val ∘ u
  have bound (j : Nat) : u j < b ∧ v.dep (u j) ≤ d := by
    dsimp only [u,muxWire]
    split
    · next h => exact ⟨(ha j h).lt,(ha j h).depth⟩
    · split
      · next h => exact ⟨(hd _ h).lt,(hd _ h).depth⟩
      · have z := ha 0 (by omega)
        exact ⟨z.lt,z.depth⟩
  have hm := Layout.models (v := v) (x := x) (u := u) (b := b) (d := d)
    (fun j => ⟨(bound j).1,rfl,(bound j).2⟩) (muxExpr M)
  have he : readPort (rounds M) x = o := by
    apply readPort_eq (fun i h => Nat.lt_of_lt_of_le (hb i h) (rounds_cover M))
    intro j hj
    simpa only [x,Function.comp_apply,u,muxWire,ite_eq_left hj,Expr.eval] using (ha j hj).eval
  have hf (i : Nat) (hi : i < M) : x (1+rounds M+i) = f i := by
    simp only [x, Function.comp_apply, u, muxWire, ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _)),
      Nat.add_sub_cancel_left, ite_eq_left hi]
    exact (hd i hi).eval
  apply (patch_spec hm (mux_depth M)).map
  exact fun _ ht => ⟨ht.lt, ht.eval.trans (mux_eval he hb hf),
    Nat.le_trans ht.depth (Nat.le_of_eq (Nat.add_assoc _ _ _))⟩

#print axioms mux_depth
#print axioms mux_spec

end CCV.SeriesDag.Encoded
