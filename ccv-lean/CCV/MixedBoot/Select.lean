import CCV.MixedBoot.Local

namespace CCV.MixedBoot.Total

open Sharing Words MixedSchedule
open Encoding.Extra.Mixed (Data size size_bounds)
open MixedInput (inputs isolate)

variable {m P a N z d : Nat} (hn : 3 ≤ a+1)

/-- Read the prefix panel expression as it stands, without interpreting it
    as a count of well-formed rows. -/
theorem hit_eval (b : Data m P (a+1)) (i : Fin (pad P)) (r : Fin P) (j : Fin 17) :
    (Boot.addressExpr m (a+1) i r j).eval b.env = Boot.hit b i r j := by
  have hr := r.isLt
  have hk : i.val-j.val < MixedInput.pitch P := by
    have := i.isLt
    unfold pad at this
    unfold MixedInput.pitch
    omega
  rw [Boot.addressExpr, Expr.eval, Expr.eval, Boot.hit,
    MixedInput.output_pos b (by omega) (by omega) hk, MixedInput.display,
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    Nat.add_sub_cancel_left, (MixedInput.panel_matches b).eval_isolate]

def merge {α : Type} (T : Nat) (x y : Nat → α) (k : Nat) : α :=
  if k < T then x k else y (k-T)

private theorem unpack_pair (r : Fin P) (j : Fin 17) :
    MixedSchedule.splitAt (u := P) (v := 17) ⟨(pair r j).val,(pair r j).isLt⟩ = (r,j) := split_pair r j

/-- The first portion is the original input. The appended `P*17` wires
    supply one bit of the same coordinate at every possible local slot. -/
def selector (m N : Nat) (i : Fin (pad P)) : Expr :=
  let T := inputs m P N
  Encoding.Circuit.clip (T+P*17) (Encoding.anyTree (P*17) fun k =>
    if hk : k < P*17 then
      let q := MixedSchedule.splitAt (u := P) (v := 17) ⟨k,hk⟩
      .and (isolate m P N (Boot.addressExpr m N i q.1 q.2)) (.var (T+k))
    else .lit false)

theorem selector_depth (m N : Nat) (i : Fin (pad P)) :
    (selector m N i).depth ≤ Boot.fieldDepth m P N := by
  have hp : P*17 ≤ 2^(size m P N+4) := by
    have := (size_bounds m P N).1
    rw [Nat.pow_add]
    omega
  rw [selector, Encoding.Circuit.clip_depth]
  refine Nat.le_trans (Encoding.depth_anyTree_of_le (d := MixedInput.short m P N+2) hp ?_)
    (by unfold Boot.fieldDepth; omega)
  intro k hk
  let q := MixedSchedule.splitAt (u := P) (v := 17) ⟨k,hk⟩
  have := MixedInput.start_depth m P N q.1.val (i.val-q.2.val)
  simp only [dite_eq_left hk, Expr.depth, MixedInput.depth_isolate, Boot.addressExpr]
  unfold q at this
  omega

theorem selector_eval (b : Data m P (a+1)) (i : Fin (pad P)) (u : Env) :
    (selector m (a+1) i).eval (merge (inputs m P (a+1)) b.env u) = true ↔
      ∃ r : Fin P, ∃ j : Fin 17, Boot.hit b i r j = true ∧ u (pair r j) = true := by
  let T := inputs m P (a+1)
  let env := RowLayout.truncate (T+P*17) (merge T b.env u)
  have hm : MixedInput.Matches b env := by
    intro k hk
    change k < T at hk
    unfold env
    rw [RowLayout.truncate, ite_eq_left (by omega), merge, ite_eq_left hk]
  have bit (k : Nat) (hk : k < P*17) : env (T+k) = u k := by
    unfold env
    rw [RowLayout.truncate, ite_eq_left (by omega), merge, ite_eq_right (by omega),
      Nat.add_sub_cancel_left]
  rw [selector, RowLayout.clip_val, Encoding.eval_anyTree]
  constructor
  · rintro ⟨k,hk,h⟩
    let q := MixedSchedule.splitAt (u := P) (v := 17) ⟨k,hk⟩
    rw [dite_eq_left hk, Expr.eval, Bool.and_eq_true, hm.eval_isolate, hit_eval, Expr.eval] at h
    refine ⟨q.1,q.2,h.1,?_⟩
    rw [show pair q.1 q.2 = ⟨k,hk⟩ from pair_split _]
    exact (bit k hk).symm.trans h.2
  · rintro ⟨r,j,hr,hj⟩
    refine ⟨(pair r j).val, (pair r j).isLt, ?_⟩
    rw [dite_eq_left (pair r j).isLt]
    simp only [unpack_pair, Expr.eval, Bool.and_eq_true]
    rw [hm.eval_isolate, hit_eval]
    exact ⟨hr,(bit _ (pair r j).isLt).trans hj⟩

def values (b : Data m P (a+1)) (c : Fin (a+1)) (t : Fin (width P (a+1))) : Env :=
  fun k => if h : k < P*17 then
    let q := MixedSchedule.splitAt (u := P) (v := 17) ⟨k,h⟩
    (candidate hn m q.1 q.2 c t).eval b.env
  else false

theorem select_bank (b : Data m P (a+1)) (i : Fin (pad P)) (c : Fin (a+1))
    (t : Fin (width P (a+1))) :
    (selector m (a+1) i).eval (merge (inputs m P (a+1)) b.env (values hn b c t)) =
      (Boot.bank hn b i c).getLsbD t.val := by
  apply Bool.eq_iff_iff.mpr
  rw [selector_eval, Boot.bank, Boot.word_bit _ t.isLt]
  simp only [Boot.bit, Boot.select, Boot.orBits_iff, Bool.and_eq_true]
  apply exists_congr
  intro r
  apply exists_congr
  intro j
  rw [values, dite_eq_left (pair r j).isLt]
  simp only [unpack_pair, candidate_bit hn b]

#print axioms hit_eval
#print axioms selector_depth
#print axioms selector_eval
#print axioms select_bank

end CCV.MixedBoot.Total
