import CCV.Encoding.ExtraMixedCodec
import CCV.Encoding.Tree

namespace CCV.Encoding.Extra.Mixed

open Model Words

variable {m n N k d : Nat}

def allFin (t : Nat) (f : Fin t → Expr) : Expr :=
  allTree t fun j => if h : j < t then f ⟨j,h⟩ else .lit true

theorem eval_allFin (ρ : Nat → Bool) (t : Nat) (f : Fin t → Expr) :
    (allFin t f).eval ρ = true ↔ ∀ i, (f i).eval ρ = true := by
  rw [allFin, eval_allTree]
  exact ⟨fun h i => by simpa [i.isLt] using h i.val i.isLt,
    fun h j hj => by simpa [hj] using h ⟨j,hj⟩⟩

theorem depth_allFin {t : Nat} {f : Fin t → Expr} (ht : t ≤ 2^k)
    (hf : ∀ i, (f i).depth ≤ d) : (allFin t f).depth ≤ d + k := by
  apply depth_allTree_of_le ht
  intro j hj
  rw [dite_eq_left hj]
  exact hf _

def fieldEq (m k j a : Nat) := eqBits (m + k * j) k a

/-- The alternative count `2^k` is at most twice `15 + m + 2*n + N` at mixed width. -/
def mux (m k j : Nat) (f : Nat → Expr) : Expr :=
  anyTree (2^k) fun a => .and (fieldEq m k j a) (f a)

theorem eval_fieldEq {t : Nat} (b : Tape m k t) (j a : Nat) :
    (fieldEq m k j a).eval b.env = true ↔ b.field j = a := eval_eqBits b.env _ _ _

theorem eval_mux {t : Nat} (b : Tape m k t) (j : Nat) (f : Nat → Expr) :
    (mux m k j f).eval b.env = (f (b.field j)).eval b.env := by
  apply Bool.eq_iff_iff.mpr
  simp only [mux, eval_anyTree, Expr.eval, Bool.and_eq_true, eval_fieldEq]
  constructor
  · rintro ⟨_, _, rfl, h⟩
    exact h
  · exact fun h => ⟨b.field j, val_lt _ _ _, rfl, h⟩

theorem depth_fieldEq (m k j a : Nat) : (fieldEq m k j a).depth ≤ k + 1 :=
  depth_eqBits_of_le _ _ _ (Nat.le_of_lt Nat.lt_two_pow_self)

theorem depth_mux {f : Nat → Expr} (m k j : Nat) (hf : ∀ a, (f a).depth ≤ d) :
    (mux m k j f).depth ≤ d + (2*k + 2) := by
  rw [show d + (2*k+2) = d + k + 2 + k by omega]
  apply depth_anyTree_of_le (Nat.le_refl (2^k))
  intro a _
  have := depth_fieldEq m k j a
  have := hf a
  rw [Expr.depth]
  omega

def blank (r : Record N) : Record N := { r with images := fun _ => 0 }

def header (m n N i : Nat) (f : Record N → Expr) : Expr :=
  let k := size m n N
  let read := fun j => mux m k (j + (N+5)*i)
  read 0 fun t => read 1 fun p => read 2 fun q => read 3 fun a => read 4 fun b =>
    f {tag := t, p, q, a, b}

theorem eval_header (b : Data m n N) (i : Fin n) (f : Record N → Expr) :
    (header m n N i.val f).eval b.env = (f (blank (record b i))).eval b.env := by
  simp only [header, eval_mux b]
  rfl

theorem depth_header {f : Record N → Expr} (m n i : Nat) (hf : ∀ r, (f r).depth ≤ d) :
    (header m n N i f).depth ≤ d + (10 * size m n N + 10) := by
  let k := size m n N
  rw [show d + (10 * size m n N + 10) =
    d + (2*k+2) + (2*k+2) + (2*k+2) + (2*k+2) + (2*k+2) by unfold k; omega]
  apply depth_mux
  intro t
  apply depth_mux
  intro p
  apply depth_mux
  intro q
  apply depth_mux
  intro a
  apply depth_mux
  exact fun _ => hf _

def portList (r : Record N) : List Nat :=
  match r.tag with
  | 4 | 5 | 6 | 11 | 12 | 15 => [r.p]
  | 7 | 13 | 14 => [r.p, r.q]
  | _ => []

theorem portList_code (g : Gate N) : portList (blank (code g)) = g.refs := by
  cases g with
  | load u => cases u <;> rfl
  | const b => cases b <;> rfl
  | _ => rfl

def wire (m n N i u p : Nat) : Expr :=
  header m n N i fun r => .lit (decide ((portList r)[u]? = some p))

theorem Reads.eval_wire {b : Data m n N} {ds : Rows n N} (h : Reads b ds)
    (i : Fin n) (u p : Nat) :
    (wire m n N i.val u p).eval b.env = true ↔ (ds i).refs[u]? = some p := by
  rw [wire, eval_header b i, (h i).1, portList_code, Expr.eval, decide_eq_true_eq]

theorem depth_wire (m n N i u p : Nat) : (wire m n N i u p).depth ≤ 10 * size m n N + 10 := by
  unfold wire
  exact Nat.le_trans (depth_header (d := 0) _ _ _ (fun _ => Nat.le_refl 0))
    (Nat.le_of_eq (Nat.zero_add _))

theorem size_bounds (m n N : Nat) :
    15 + m + 2*n + N < 2^size m n N ∧ 2^size m n N ≤ 2*(15 + m + 2*n + N) := by
  refine ⟨Nat.lt_log2_self, ?_⟩
  rw [size, width, Nat.pow_succ, Nat.mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.log2_self_le (by omega))

#print axioms Reads.eval_wire
#print axioms depth_wire

end CCV.Encoding.Extra.Mixed
