import CCV.MixedSchedule.BootChunk
import CCV.MixedSchedule.BootRoute

namespace CCV.MixedSchedule.Boot

open Words MixedInput Encoding.Extra.Mixed

variable {m P a n d h : Nat} (hn : 3 ≤ a+1) {u : Data m P (a+1)}

private def eraseTable : Model.Gate (a+1) → Model.Gate (a+1)
  | .perm _ p => .perm (fun _ => 0) p
  | g => g

private theorem blank_eq (g : Model.Gate (a+1)) : blank (code g) = code (eraseTable g) := by
  cases g with
  | const b => cases b <;> rfl
  | load v => cases v <;> rfl
  | _ => rfl

/-- The five header fields suffice. In particular there is no search over atom tables. -/
theorem blank_chunk (g : Model.Gate (a+1)) :
    Congruence.Boot.chunk hn ((blank (code g)).parse.getD .pad) = Congruence.Boot.chunk hn g := by
  rw [blank_eq, parse_code, Option.getD_some]
  cases g <;> try rfl
  case perm f p => rw [eraseTable, perm_chunk, perm_chunk]

abbrev Test (a : Nat) := Option (Spin.Coordinates.Data a) → Bool

def localExpr (m : Nat) (r : Fin P) (j : Fin 17) (f : Test a) : Expr :=
  header m P (a+1) r.val fun z =>
    .lit (f (Congruence.Boot.chunk hn (z.parse.getD .pad))[j.val]?.join)

theorem local_eval (ha : ok u = true) (r : Fin P) (j : Fin 17) (f : Test a) :
    (localExpr hn m r j f).eval u.env = f (block hn u r)[j.val]?.join := by
  rw [localExpr, eval_header u r, ((accepted ha).1 r).1, blank_chunk]
  rfl

def addressExpr (m N : Nat) (i : Fin (pad P)) (r : Fin P) (j : Fin 17) : Expr :=
  .and (.lit (decide (j.val ≤ i.val))) (start m P N r.val (i.val-j.val))

theorem address_eval (ha : ok u = true) (i : Fin (pad P)) (r : Fin P) (j : Fin 17) :
    (addressExpr m (a+1) i r j).eval u.env = hit u i r j := by
  have hr := (accepted ha).1
  apply Bool.eq_iff_iff.mpr
  rw [addressExpr, Expr.eval, Expr.eval, Bool.and_eq_true, decide_eq_true_eq,
    start_eval hr (Nat.le_of_lt r.isLt) u.input, hit_iff ha, base,
    startAt_eq hr (Nat.le_of_lt r.isLt)]
  omega

private def reduce {n : Nat} (f : Fin n → Expr) : Expr :=
  Encoding.anyTree n fun i => if hi : i < n then f ⟨i,hi⟩ else .lit false

private theorem reduce_eval (ρ : Nat → Bool) (f : Fin n → Expr) :
    (reduce f).eval ρ = orBits (fun i => (f i).eval ρ) := by
  apply Bool.eq_iff_iff.mpr
  rw [reduce, Encoding.eval_anyTree, orBits_iff]
  constructor
  · rintro ⟨i,hi,hv⟩
    rw [dite_eq_left hi] at hv
    exact ⟨_, hv⟩
  · rintro ⟨i,hi⟩
    exact ⟨i.val, i.isLt, by rw [dite_eq_left i.isLt]; exact hi⟩

private theorem reduce_depth {f : Fin n → Expr} (hn : n ≤ 2^h)
    (hf : ∀ i, (f i).depth ≤ d) : (reduce f).depth ≤ d+h := by
  apply Encoding.depth_anyTree_of_le hn
  intro i hi
  rw [dite_eq_left hi]; exact hf _

def gather (m : Nat) (i : Fin (pad P)) (f : Test a) : Expr :=
  reduce fun r : Fin P => reduce fun j : Fin 17 =>
    .and (addressExpr m (a+1) i r j) (localExpr hn m r j f)

theorem gather_eval (ha : ok u = true) (i : Fin (pad P)) (f : Test a) :
    (gather hn m i f).eval u.env = select hn u i f := by
  simp only [gather, reduce_eval, Expr.eval, address_eval ha, local_eval hn ha, select]

/-- Encode relative to the vacant-slot bit. This permits OR routing even for the
    low denominator bit, which must be one (the dummy fraction is 0/1). -/
def field (m : Nat) (i : Fin (pad P)) (f : Test a) : Expr :=
  isolate m P (a+1) (.xor (.lit (f none)) (gather hn m i fun v => f none ^^ f v))

theorem field_eval (ha : ok u = true) (i : Fin (pad P)) (f : Test a) :
    (field hn m i f).eval u.env = f (boot hn u)[i.val]?.join := by
  have h : Matches u u.env := fun _ _ => rfl
  rw [field, h.eval_isolate, Expr.eval, Expr.eval, gather_eval hn ha,
    select_eq hn ha _ _ (by simp)]
  simp

def fieldDepth (m P N : Nat) := short m P N + 8 + size m P N

theorem field_depth (m : Nat) (i : Fin (pad P)) (f : Test a) :
    (field hn m i f).depth ≤ fieldDepth m P (a+1) := by
  have hp : P ≤ 2^size m P (a+1) := by have := (size_bounds m P (a+1)).1; omega
  have hg (g : Test a) : (gather hn m i g).depth ≤ short m P (a+1) + 7 + size m P (a+1) := by
    apply reduce_depth hp
    intro r
    apply reduce_depth (d := short m P (a+1) + 2) (h := 5) (by decide)
    intro j
    have hl : (localExpr hn m r j g).depth ≤ 0 + (10 * size m P (a+1) + 10) :=
      depth_header (d := 0) _ _ _ (fun _ => Nat.le_refl 0)
    have hs := start_depth m P (a+1) r.val (i.val-j.val)
    rw [Expr.depth, addressExpr, Expr.depth, Expr.depth]
    unfold short at *
    omega
  rw [field, depth_isolate, Expr.depth, Expr.depth, fieldDepth]
  have := hg (fun v => f none ^^ f v)
  omega

#print axioms blank_chunk
#print axioms field_eval
#print axioms field_depth

end CCV.MixedSchedule.Boot
