import CCV.MixedBoot.Bank

namespace CCV.MixedBoot.Total

open Sharing Words MixedSchedule Encoding.Extra.Mixed
open MixedInput (inputs records isolate)

variable {m P a N : Nat} (hn : 3 ≤ a+1)

/-- On an arbitrary string `records` uses `parse`, not `decode`: a permutation
    requires in-range images, but not injectivity or canonical unused fields. -/
def allowed (m P N r : Nat) : Expr := header m P N r fun z =>
  if z.tag = 12 then allFin N fun i =>
    mux m (size m P N) (colImage N r i) fun t => .lit (decide (t < N))
  else .lit true

private theorem allowed_eval (b : Data m P N) (r : Fin P) :
    (allowed m P N r).eval b.env = true ↔
      ((record b r).tag = 12 → ∀ i, (record b r).images i < N) := by
  rw [allowed, eval_header b r]
  split
  next he =>
    rw [imp_iff_right (show (record b r).tag = 12 from he)]
    simp only [eval_allFin, eval_mux b, Expr.eval, decide_eq_true_eq]
    rfl
  next he =>
    exact ⟨fun _ h => False.elim (he h), fun _ => rfl⟩

private theorem no_table (z : Record N) (hz : z.tag ≠ 12) :
    (blank z).parse = z.parse := by
  simp only [Record.parse, blank]
  split <;> first | rfl | contradiction

private theorem permitted (z : Record (a+1)) (h : z.tag = 12 → ∀ i, z.images i < a+1) :
    Congruence.Boot.chunk hn ((blank z).parse.getD .pad) =
      Congruence.Boot.chunk hn (z.parse.getD .pad) := by
  by_cases ht : z.tag = 12
  · have hb : ∀ i, (blank z).images i < a+1 := fun _ => Nat.succ_pos _
    rw [Record.parse, Record.parse, show (blank z).tag = 12 from ht, ht]
    simp only [dite_eq_left hb, dite_eq_left (h ht), Option.getD_some, Boot.perm_chunk]
  rw [no_table z ht]

/-- A failed local permutation lookup decodes to `.pad`, whose block is empty. -/
private theorem forbidden (z : Record (a+1)) (h : ¬ (z.tag = 12 → ∀ i, z.images i < a+1)) :
    Congruence.Boot.chunk hn (z.parse.getD .pad) = [] := by
  have ht : z.tag = 12 := by
    by_cases he : z.tag = 12
    · exact he
    · exact False.elim (h (fun e => False.elim (he e)))
  have hb : ¬ ∀ i, z.images i < a+1 := fun ha => h (fun _ => ha)
  rw [Record.parse, ht]
  simp only [dite_eq_right hb, Option.getD_none]
  rfl

def field (m : Nat) (r : Fin P) (j : Fin 17) (f : Boot.Test a) : Expr :=
  isolate m P (a+1) (.xor (.lit (f none)) (.and (allowed m P (a+1) r)
    (Boot.localExpr hn m r j fun u => f none ^^ f u)))

theorem field_eval (b : Data m P (a+1)) (r : Fin P) (j : Fin 17) (f : Boot.Test a) :
    (field hn m r j f).eval b.env = f (Boot.block hn b r)[j.val]?.join := by
  have he : MixedInput.Matches b b.env := fun _ _ => rfl
  rw [field, he.eval_isolate, Expr.eval, Expr.eval, Expr.eval, Boot.localExpr,
    eval_header b r, Expr.eval, Boot.block, records]
  by_cases h : (allowed m P (a+1) r).eval b.env = true
  · rw [permitted hn _ ((allowed_eval b r).mp h), h]
    simp
  · rw [forbidden hn _ (mt (allowed_eval b r).mpr h), (Bool.not_eq_true _).mp h]
    simp

theorem field_depth (m : Nat) (r : Fin P) (j : Fin 17) (f : Boot.Test a) :
    (field hn m r j f).depth ≤ Boot.fieldDepth m P (a+1) := by
  let k := size m P (a+1)
  have hN : a+1 ≤ 2^k := by have := (size_bounds m P (a+1)).1; unfold k; omega
  have ha : (allowed m P (a+1) r).depth ≤ (2*k+2+k) + (10*k+10) := by
    apply depth_header
    intro z
    split
    · apply depth_allFin hN
      intro i
      exact Nat.le_trans (depth_mux (d := 0) _ _ _ (fun _ => Nat.le_refl _)) (by simp [k])
    · exact Nat.zero_le _
  have hb (g : Boot.Test a) : (Boot.localExpr hn m r j g).depth ≤ 0 + (10*k+10) :=
    depth_header (d := 0) _ _ _ (fun _ => Nat.le_refl _)
  have := hb (fun u => f none ^^ f u)
  simp only [field, MixedInput.depth_isolate, Expr.depth, Boot.fieldDepth, MixedInput.short]
  unfold k at *
  omega

def top (m : Nat) (r : Fin P) (j : Fin 17) (c : Fin (a+1)) : Word := fun t =>
  field hn m r j fun v => (BitVec.ofInt (shortWidth P (a+1)) (Boot.raw v c).num).getLsbD t

def bot (m : Nat) (r : Fin P) (j : Fin 17) (c : Fin (a+1)) : Word := fun t =>
  field hn m r j fun v => Encoding.Extra.digit (Boot.raw v c).den t

def candidate (m : Nat) (r : Fin P) (j : Fin 17) (c : Fin (a+1)) : Word :=
  quant (shortWidth P (a+1)) (width P (a+1)) (bits P (a+1)) (top hn m r j c) (bot hn m r j c)

theorem candidate_val (b : Data m P (a+1)) (r : Fin P) (j : Fin 17) (c : Fin (a+1)) :
    sval b.env (2*width P (a+1)+1) (candidate hn m r j c) =
      Spin.Grid.code (grid P (a+1)) (Boot.raw (Boot.block hn b r)[j.val]?.join c) := by
  let q := Boot.raw (Boot.block hn b r)[j.val]?.join c
  have ht : a+1 ≤ 2^ell P (a+1) := Nat.le_trans
    (by omega : a+1 ≤ coords P (a+1) + (a+1) + stages P + 8) (Series.rounds_cover _)
  have h : Boot.Short (4*ell P (a+1)+11) q := Boot.chunk_short hn ht (records b r) j.val c
  apply quant_val b.env _ _ q (show shortWidth P (a+1) ≤ width P (a+1) by
    unfold shortWidth width bits; omega) (show bits P (a+1) < width P (a+1) by unfold width; omega)
  · have hx : q.num.natAbs < 2^(shortWidth P (a+1)-1) :=
      Nat.lt_of_le_of_lt h.1 (Nat.pow_lt_pow_right (by decide) (by unfold shortWidth; omega))
    have hs : Series.Signed (shortWidth P (a+1)) q.num := by
      unfold Series.Signed Series.radix
      omega
    unfold Series.Signed Series.radix at hs
    simp only [Int.natCast_pow, Int.cast_ofNat_Int] at hs
    refine Eq.trans (word_sval (v := BitVec.ofInt (shortWidth P (a+1)) q.num) ?_)
      (BitVec.toInt_ofInt_eq_self (Nat.succ_pos _) hs.1 hs.2)
    exact fun t _ => field_eval hn b r j fun v =>
      (BitVec.ofInt (shortWidth P (a+1)) (Boot.raw v c).num).getLsbD t
  · have hy : q.den < 2^shortWidth P (a+1) :=
      Nat.lt_of_le_of_lt h.2 (Nat.pow_lt_pow_right (by decide) (by unfold shortWidth; omega))
    refine Eq.trans (Encoding.Extra.val_congr (σ := b.env) ?_) (Encoding.Extra.val_binary _ hy)
    exact fun t _ => field_eval hn b r j fun v => Encoding.Extra.digit (Boot.raw v c).den t

theorem candidate_bit (b : Data m P (a+1)) (r : Fin P) (j : Fin 17) (c : Fin (a+1))
    (t : Fin (width P (a+1))) :
    (candidate hn m r j c t).eval b.env =
      (Boot.localWord P (Boot.block hn b r)[j.val]?.join c).getLsbD t.val := by
  rw [Boot.low_bit b.env _ t.isLt (show width P (a+1) ≤ 2*width P (a+1)+1 by omega),
    candidate_val hn b]
  rfl

def candidateB (m : Nat) (src : Bus) (r : Fin P) (j : Fin 17) (c : Fin (a+1)) : Build Bus :=
  laneB (shortWidth P (a+1)) (width P (a+1)) (bits P (a+1)) (Boot.fieldDepth m P (a+1))
    src (top hn m r j c) (bot hn m r j c)

theorem candidate_spec {v : Trace} {ρ : Env} {z d : Nat} {src : Bus}
    (hx : Rep v ρ z d (inputs m P (a+1)) src Expr.var) (r : Fin P) (j : Fin 17) (c : Fin (a+1)) :
    Spec v z (candidateB hn m src r j c) (stride m P (a+1)) fun u =>
      Rep v ρ (z+stride m P (a+1)) (d+laneD (width P (a+1)) (Boot.fieldDepth m P (a+1)))
        (2*width P (a+1)+1) u (candidate hn m r j c) := by
  have hr (f : Boot.Test a) : Refs (inputs m P (a+1)) (field hn m r j f) := RowLayout.clip_refs _ _
  apply lane_spec _ _ hx
  · exact fun _ _ => hr _
  · exact fun _ _ => hr _
  · exact fun _ _ => field_depth hn m r j _
  · exact fun _ _ => field_depth hn m r j _

#print axioms field_eval
#print axioms field_depth
#print axioms candidate_val
#print axioms candidate_bit
#print axioms candidate_spec

end CCV.MixedBoot.Total
