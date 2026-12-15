import CCV.OutCursor.Syntax
import CCV.OutCursor.Operations
import CCV.MixedOut.Emit

namespace CCV.OutCursor
open BuildCursor StageCursor Layout
open MixedOut (Term emit emit_size wordN)
open Sharing (Bus Build)

def compile (a : Alu) (P n : E) (f : Cols) : {k : Nat} → ExprT k → Plan Wire
  | 0, .input j => fill (stride P n 0) (skip (signPad (source P n) 0 (f j)))
  | 0, .num c => number (work P n 0) c
  | 0, .grid => a.unit (work P n 0) (gridBit P n)
  | k+1, .lift x => fill (stride P n (k+1)) (extend (work P n k) (compile a P n f x))
  | k+1, .plus x y => fill (stride P n (k+1)) <|
      chain (compile a P n f x) fun l => chain (compile a P n f y) (widened a.add P n k l)
  | k+1, .minus x y => fill (stride P n (k+1)) <|
      chain (compile a P n f x) fun l => chain (compile a P n f y) (widened a.sub P n k l)
  | k+1, .times x y => fill (stride P n (k+1)) <|
      chain (compile a P n f x) fun l => chain (compile a P n f y) (signedMul (cap P n) (work P n k) l)
  | k+1, .sum x => fill (stride P n (k+1)) <|
      chain (group n (stride P n k) fun j => compile a P n f (x j)) (accumulate P n k)
  | _, .iteLt u v x y => branch u v (compile a P n f x) (compile a P n f y)

variable {z i k : Nat} {P n : E} {f : Cols} {F : Nat → Bus}

/-- Only the original allocation theorem is used for the size of the
    padding. The bridge also has to match the actual inner build by `rfl`. -/
private theorem atLevel {a : Plan Wire} {p : Build Bus} {X : Term (val z i n) k}
    (ha : Models z i (BusOK z i) a p)
    (h : emit (val z i P) (fun j => F j.val) X = padded (wordN (val z i P) (val z i n) k) p) :
    Models z i (BusOK z i) (fill (stride P n k) a) (emit (val z i P) (fun j => F j.val) X) := by
  rw [h]
  refine fill_models (stride_eq ..) ?_ ha
  rw [← h]
  exact fun _ => emit_size ..

theorem compile_models (a : Alu) (P n : E) (hf : ColsOK z i f F)
    {x : ExprT k} {X : Term (val z i n) k} (hx : Matches z i x X) :
    Models z i (BusOK z i) (compile a P n f x) (emit (val z i P) (fun j => F j.val) X) := by
  induction hx with
  | @input j t h =>
    rw [compile]
    have he := signPad_ok (source P n) 0 (hf j)
    rw [source_eq, h] at he
    exact atLevel (skip_models he) rfl
  | @num c d hd h =>
    rw [compile]
    have he := number_models (z := z) (i := i) (work P n 0) c
    rw [work_eq, h] at he
    exact he
  | grid =>
    rw [compile]
    have he := a.unit_models (z := z) (i := i) (work P n 0) (gridBit P n)
    rw [work_eq, gridBit_eq] at he
    exact he
  | @lift k _ _ _ ih =>
    rw [compile]
    exact atLevel (extend_models (work_eq z i P n k) ih) rfl
  | @plus k _ _ _ _ _ _ _ hl hr =>
    rw [compile]
    exact atLevel (hl.chain fun _ _ hu => hr.chain fun _ _ hv =>
      widened_models a.add_models P n k hu hv) rfl
  | @minus k _ _ _ _ _ _ _ hl hr =>
    rw [compile]
    exact atLevel (hl.chain fun _ _ hu => hr.chain fun _ _ hv =>
      widened_models a.sub_models P n k hu hv) rfl
  | @times k _ _ _ _ _ _ _ hl hr =>
    rw [compile]
    exact atLevel (hl.chain fun _ _ hu => hr.chain fun _ _ hv => product_models P n k hu hv) rfl
  | @sum k x X _ _ ih =>
    rw [compile]
    have hg := group_models (n := n) (p := fun j => emit (val z i P) (fun t => F t.val) (X j))
      (a := fun j => compile a P n f (x j)) (stride_eq z i P n k) ih (fun _ _ => emit_size ..)
    exact atLevel (hg.chain fun _ _ hu => accumulate_models P n k hu) rfl
  | left h _ ih =>
    rw [compile]
    exact branch_models (fun _ => ih) (fun h' => False.elim (Nat.not_lt.mpr h' h))
  | right h _ ih =>
    rw [compile]
    exact branch_models (fun h' => False.elim (Nat.not_lt.mpr h h')) (fun _ => ih)

#print axioms compile_models
end CCV.OutCursor
