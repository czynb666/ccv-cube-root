import CCV.PanelCursor.Base

namespace CCV.PanelCursor
open Registers IndexExpr RowCursor Encoding.Extra

variable {v : Nat}

private theorem eval_one (z : Nat) (x : Bank v) : (1 : Expr v).eval z x = 1 := rfl

private theorem eval_add (a b : Expr v) (z : Nat) (x : Bank v) :
    (a + b).eval z x = a.eval z x + b.eval z x := rfl

private theorem guard_zero (a b e : Expr v) (z : Nat) (x : Bank v) :
    (Expr.iteLt a b e 1).eval z x = 0 ↔ a.eval z x < b.eval z x ∧ e.eval z x = 0 := by
  by_cases h : a.eval z x < b.eval z x <;> simp [Expr.eval, h]

private theorem distinct_zero (a b : Expr v) (z : Nat) (x : Bank v) :
    (Expr.iteLt a b 0 (.iteLt b a 0 1)).eval z x = 0 ↔ a.eval z x ≠ b.eval z x := by
  by_cases h : a.eval z x < b.eval z x <;> by_cases g : b.eval z x < a.eval z x <;>
    simp [Expr.eval, h, g] <;> omega

/-- Dispatch on the header tag, saturating at the first invalid tag. -/
private def selectTag (t : Expr v) (arm : Nat → Expr v) : Nat → Expr v
  | 0 => arm 0
  | k+1 => .iteLt t (.lit (k+1)) (selectTag t arm k) (arm (k+1))

private theorem eval_selectTag (t : Expr v) (arm : Nat → Expr v) (k z : Nat) (x : Bank v) :
    (selectTag t arm k).eval z x = (arm (min (t.eval z x) k)).eval z x := by
  induction k with
  | zero => simp [selectTag]
  | succ k ih =>
    rw [selectTag, Expr.eval, Expr.eval, ih]
    split
    · rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]
    · rw [Nat.min_eq_right (by omega)]

/-- Zero means that the five fields alone encode a legal gate with all images
    set to zero. In particular, unused fields must themselves vanish. -/
private def badFields (m N p q a b : Expr v) : Nat → Expr v
  | 0 | 2 | 3 | 8 | 9 => p + q + a + b
  | 1 => .iteLt p m (q + a + b) 1
  | 4 | 5 | 6 | 11 => q + a + b
  | 7 | 13 => a + b
  | 10 => .iteLt a N (p + q + b) 1
  | 12 => .iteLt N 2 (q + a + b) 1
  | 14 => .iteLt a N (.iteLt b N (.iteLt a b 0 (.iteLt b a 0 1)) 1) 1
  | 15 => .iteLt a N (q + b) 1
  | _ => 1

private theorem zeroTable (N t p q a b : Nat) :
    Mixed.TableOK ({tag := t, p, q, a, b} : Mixed.Record N) ↔ N < 2 := by
  constructor
  · rintro ⟨_, hi⟩
    apply Nat.lt_of_not_ge
    intro h
    have e := hi ⟨0, by omega⟩ ⟨1, by omega⟩ rfl
    exact Nat.zero_ne_one (congrArg Fin.val e)
  · intro h
    refine ⟨fun i => ?_, fun i j _ => Fin.ext (by omega)⟩
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt

open Mixed in
private theorem badFields_iff (m N p q a b : Expr v) (t z : Nat) (x : Bank v) :
    (badFields m N p q a b t).eval z x = 0 ↔
      Good (m.eval z x) (⟨t, p.eval z x, q.eval z x, a.eval z x, b.eval z x,
        fun _ => 0⟩ : Record (N.eval z x)) := by
  by_cases ht : t = 12
  · subst t
    rw [perm_iff rfl, zeroTable]
    simp only [badFields, guard_zero, eval_add, show (2 : Expr v).eval z x = 2 from rfl]
    omega
  constructor
  · intro h
    rw [badFields.eq_def] at h
    split at h <;> simp only [guard_zero, distinct_zero, eval_add, eval_one] at h
    case' h_1 => refine ⟨.pad, ?_⟩
    case' h_2 => refine ⟨.const false, ?_⟩
    case' h_3 => refine ⟨.const true, ?_⟩
    case' h_4 => refine ⟨.load .bot, ?_⟩
    case' h_5 => refine ⟨.load .top, ?_⟩
    case' h_6 => refine ⟨.input (p.eval z x), ?_⟩
    case' h_7 => refine ⟨.drop (p.eval z x), ?_⟩
    case' h_8 => refine ⟨.copy (p.eval z x), ?_⟩
    case' h_9 => refine ⟨.neg (p.eval z x), ?_⟩
    case' h_10 => refine ⟨.dual (p.eval z x), ?_⟩
    case' h_11 => refine ⟨.cmp (p.eval z x) (q.eval z x), ?_⟩
    case' h_12 => refine ⟨.meetJoin (p.eval z x) (q.eval z x), ?_⟩
    case' h_13 => refine ⟨.load (.atom ⟨a.eval z x, by omega⟩), ?_⟩
    case h_14 => contradiction
    case' h_15 => refine ⟨.pack ⟨a.eval z x, by omega⟩
        ⟨b.eval z x, by omega⟩ (p.eval z x) (q.eval z x), ?_⟩
    case' h_16 => refine ⟨.split ⟨a.eval z x, by omega⟩ (p.eval z x), ?_⟩
    case h_17 => contradiction
    all_goals
      simp [Record.eq_iff, code, InputOK, Model.Gate.paramsOK, Fin.ext_iff] <;> omega
  · rintro ⟨g, he, hi, hp⟩
    obtain ⟨et, ep, eq, ea, eb, -⟩ := (Record.eq_iff ..).mp he
    change t = (code g).tag at et
    rw [et]
    cases g
    case' const c => cases c
    case' load u => cases u
    case perm => exact (ht et).elim
    all_goals
      simp [code, InputOK, Model.Gate.paramsOK, Fin.ext_iff] at ep eq ea eb hi hp
      simp [code, badFields, guard_zero, distinct_zero, eval_add, ep, eq, ea, eb] <;> assumption

def checkSmall (m N t p q a b : Expr v) : Term v :=
  .iteLt (selectTag t (badFields m N p q a b) 16) 1 (.lit true) (.lit false)

theorem eval_checkSmall (m N t p q a b : Expr v) (z : Nat) (x : Bank v) :
    (checkSmall m N t p q a b).eval z x = .lit (Mixed.checkSmall
      (m.eval z x) (⟨t.eval z x, p.eval z x, q.eval z x, a.eval z x, b.eval z x,
        fun _ => 0⟩ : Mixed.Record (N.eval z x))) := by
  have sat : badFields m N p q a b (min (t.eval z x) 16) =
      badFields m N p q a b (t.eval z x) := by
    rcases Nat.le_total (t.eval z x) 16 with h | h
    · rw [Nat.min_eq_left h]
    rw [Nat.min_eq_right h]
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
    rw [hk, Nat.add_comm 16]
    rfl
  rw [checkSmall, Term.eval, eval_selectTag, sat, eval_one]
  simp only [Nat.lt_one_iff, badFields_iff, ← Mixed.checkSmall_iff, Term.eval]
  split <;> simp_all

private def ltLiteral (a b : Expr v) : Term v := .iteLt a b (.lit true) (.lit false)

private theorem eval_ltLiteral (a b : Expr v) (z : Nat) (x : Bank v) :
    (ltLiteral a b).eval z x = .lit (decide (a.eval z x < b.eval z x)) := by
  by_cases h : a.eval z x < b.eval z x <;> simp [ltLiteral, Term.eval, h]

private def whenEq (a b : Expr v) (yes no : Term v) : Term v :=
  .iteLt (.iteLt a b 0 (.iteLt b a 0 1)) 1 no yes

private theorem eval_whenEq (a b : Expr v) (yes no : Term v) (z : Nat) (x : Bank v) :
    (whenEq a b yes no).eval z x =
      if a.eval z x = b.eval z x then yes.eval z x else no.eval z x := by
  simp only [whenEq, Term.eval, eval_one, Nat.lt_one_iff, distinct_zero, ite_not]

private def imageCol (N i : Expr v) : Expr (v+1) := .var 0 + 5 + ((N+5)*i).wk

private theorem eval_imageCol (N i : Expr v) (z j : Nat) (x : Bank v) :
    (imageCol N i).eval z (push j x) = j + 5 + (N.eval z x + 5) * i.eval z x := by
  simp only [imageCol, eval_add, Expr.eval_wk]
  rfl

def zeroImages (m n N i : Expr v) : Term v :=
  allFin N (fieldEq m.wk n.wk N.wk (imageCol N i) 0)

theorem eval_zeroImages (m n N i : Expr v) (z : Nat) (x : Bank v) :
    (zeroImages m n N i).eval z x =
      Mixed.zeroImages (m.eval z x) (n.eval z x) (N.eval z x) (i.eval z x) := by
  simp only [zeroImages, eval_allFin, eval_fieldEq, eval_imageCol, Expr.eval_wk, Mixed.zeroImages]
  rfl

private theorem eval_innerFin (N : Expr v) (body : Term (v+3)) (z u a : Nat) (x : Bank v) :
    (allFin N.wk.wk body).eval z (push u (push a x)) =
      Mixed.allFin (N.eval z x) (fun b => body.eval z (push b.val (push u (push a x)))) := by
  rw [eval_allFin]
  refine congrArg (fun d => Mixed.allFin d (fun b => body.eval z (push b.val (push u (push a x))))) ?_
  simp only [Expr.eval_wk]
  rfl

/-- At the innermost test, registers 0, 1, 2 hold the second index, the
    proposed image, and the first index. The diagonal branch is a literal. -/
def permImages (m n N i : Expr v) : Term v :=
  allFin N <| mux m.wk n.wk N.wk (imageCol N i) <|
    .and (ltLiteral (.var 0) N.wk.wk) <| allFin N.wk.wk <|
      whenEq (.var 2) (.var 0) (.lit true)
        (.not (fieldEq m.wk.wk.wk n.wk.wk.wk N.wk.wk.wk (imageCol N.wk.wk i.wk.wk) (.var 1)))

theorem eval_permImages (m n N i : Expr v) (z : Nat) (x : Bank v) :
    (permImages m n N i).eval z x =
      Mixed.permImages (m.eval z x) (n.eval z x) (N.eval z x) (i.eval z x) := by
  rw [permImages, eval_allFin]
  simp only [eval_mux, Term.eval, eval_innerFin, eval_ltLiteral, eval_whenEq,
    eval_fieldEq, eval_imageCol, Expr.eval_wk, Mixed.permImages, Fin.ext_iff]
  rfl

private def zeroTail (q a b : Expr v) : Term v := ltLiteral (q + a + b) 1

private theorem eval_zeroTail (q a b : Expr v) (z : Nat) (x : Bank v) :
    (zeroTail q a b).eval z x =
      .lit (decide (q.eval z x = 0 ∧ a.eval z x = 0 ∧ b.eval z x = 0)) := by
  rw [zeroTail, eval_ltLiteral, eval_one, eval_add, eval_add]
  refine congrArg Words.Expr.lit (Bool.eq_iff_iff.mpr ?_)
  simp only [decide_eq_true_eq]
  omega

private theorem eval_bankSmall (m N : Expr v) (z : Nat) (x : Bank v)
    (r : Mixed.Record (N.eval z x)) :
    (checkSmall m.wk.wk.wk.wk.wk N.wk.wk.wk.wk.wk (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)).eval
      z (recordBank r x) = .lit (Mixed.checkSmall (m.eval z x) (Mixed.blank r)) := by
  have h (e : Expr v) : e.wk.wk.wk.wk.wk.eval z (recordBank r x) = e.eval z x := by
    simp only [Expr.eval_wk]
    rfl
  rw [eval_checkSmall, h m, h N]
  rfl

def goodRow (m n N i : Expr v) : Term v :=
  let small := checkSmall m.wk.wk.wk.wk.wk N.wk.wk.wk.wk.wk
    (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)
  header m n N i <| whenEq (.var 4) 12
    (.and (zeroTail (.var 2) (.var 1) (.var 0)) (permImages m n N i).wk.wk.wk.wk.wk)
    (.and small (zeroImages m n N i).wk.wk.wk.wk.wk)

theorem eval_goodRow (m n N i : Expr v) (z : Nat) (x : Bank v) :
    (goodRow m n N i).eval z x =
      Mixed.goodRow (m.eval z x) (n.eval z x) (N.eval z x) (i.eval z x) := by
  simp only [goodRow, eval_header, eval_whenEq, Term.eval, eval_zeroTail, eval_bankSmall,
    Term.eval_wk, eval_permImages, eval_zeroImages, Mixed.goodRow, Mixed.header]
  rfl

def syntaxTest (m n N : Expr v) : Term v :=
  .and (ltLiteral 2 N) (allFin n (goodRow m.wk n.wk N.wk (.var 0)))

theorem eval_syntaxTest (m n N : Expr v) (z : Nat) (x : Bank v) :
    (syntaxTest m n N).eval z x = Mixed.syntaxTest (m.eval z x) (n.eval z x) (N.eval z x) := by
  simp only [syntaxTest, Term.eval, eval_ltLiteral, eval_allFin, eval_goodRow, Expr.eval_wk,
    Mixed.syntaxTest]
  rfl

#print axioms eval_checkSmall
#print axioms eval_zeroImages
#print axioms eval_permImages
#print axioms eval_goodRow
#print axioms eval_syntaxTest

end CCV.PanelCursor
