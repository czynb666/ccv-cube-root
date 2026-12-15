import CCV.Encoding.MixedBus

namespace CCV.Encoding.Extra.Mixed

open Model Words

variable {m n N : Nat}

def Good (m : Nat) (r : Record N) : Prop :=
  ∃ g, r = code g ∧ InputOK m g ∧ g.paramsOK

def checkSmall (m : Nat) (r : Record N) : Bool :=
  match r.decode m with
  | none => false
  | some g => decide g.paramsOK

theorem checkSmall_iff (m : Nat) (r : Record N) : checkSmall m r = true ↔ Good m r := by
  have hg : Good m r ↔ ∃ g, r.decode m = some g ∧ g.paramsOK := by
    simp only [Good, Record.decode_iff, and_assoc]
  rw [hg, checkSmall]
  cases r.decode m <;> simp

def TableOK (r : Record N) : Prop :=
  (∀ i, r.images i < N) ∧ (∀ i j, r.images i = r.images j → i = j)

theorem perm_iff {r : Record N} (ht : r.tag = 12) :
    Good m r ↔ (r.q = 0 ∧ r.a = 0 ∧ r.b = 0) ∧ TableOK r := by
  constructor
  · rintro ⟨g, rfl, _, hp⟩
    cases g with
    | const b => cases b <;> simp [code] at ht
    | load u => cases u <;> simp [code] at ht
    | perm f p =>
      change AtomPermutation f at hp
      exact ⟨⟨rfl,rfl,rfl⟩, fun i => (f i).isLt, fun _ _ he => hp.1 (Fin.ext he)⟩
    | _ => simp [code] at ht
  · rintro ⟨⟨hq, ha, hb⟩, hr, hi⟩
    let f : Fin N → Fin N := fun i => ⟨r.images i, hr i⟩
    refine ⟨.perm f r.p, (Record.eq_iff ..).mpr ⟨ht, rfl, hq, ha, hb, fun _ => rfl⟩,
      True.intro, ?_⟩
    exact (atomTable_nodup_iff f).mp ((atomTable_nodup_iff_injective f).mpr
      (fun {i j} he => hi i j (congrArg Fin.val he)))

theorem other_iff {r : Record N} (ht : r.tag ≠ 12) :
    Good m r ↔ checkSmall m (blank r) = true ∧ ∀ i, r.images i = 0 := by
  rw [checkSmall_iff]
  have hblank (h : ∀ i, r.images i = 0) : blank r = r :=
    (Record.eq_iff ..).mpr ⟨rfl,rfl,rfl,rfl,rfl,fun i => (h i).symm⟩
  constructor
  · intro hg
    have hz : ∀ i, r.images i = 0 := by
      obtain ⟨g, rfl, _⟩ := hg
      intro i
      cases g with
      | const b => cases b <;> rfl
      | load u => cases u <;> rfl
      | perm f p => exact False.elim (ht rfl)
      | _ => rfl
    exact ⟨by rwa [hblank hz], hz⟩
  · rintro ⟨hg, hz⟩
    rwa [hblank hz] at hg

def colImage (N i : Nat) (a : Fin N) := a.val + 5 + (N+5)*i

def zeroImages (m n N i : Nat) :=
  allFin N fun a => fieldEq m (size m n N) (colImage N i a) 0

def permImages (m n N i : Nat) :=
  let k := size m n N
  allFin N fun a => mux m k (colImage N i a) fun u =>
    .and (.lit (decide (u < N))) (allFin N fun b =>
      if a = b then .lit true else .not (fieldEq m k (colImage N i b) u))

theorem eval_zeroImages (b : Data m n N) (i : Fin n) :
    (zeroImages m n N i.val).eval b.env = true ↔ ∀ a, (record b i).images a = 0 := by
  simp only [zeroImages, eval_allFin, eval_fieldEq]
  rfl

theorem eval_permImages (b : Data m n N) (i : Fin n) :
    (permImages m n N i.val).eval b.env = true ↔ TableOK (record b i) := by
  simp only [permImages, eval_allFin, eval_mux, Expr.eval, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    refine ⟨fun a => (h a).1, ?_⟩
    intro a c he
    by_cases hac : a = c
    · exact hac
    have hx := (h a).2 c
    rw [ite_eq_right hac, Expr.eval, Bool.not_eq_true', ← Bool.not_eq_true, eval_fieldEq] at hx
    exact False.elim (hx he.symm)
  · rintro ⟨hr, hi⟩ a
    refine ⟨hr a, fun c => ?_⟩
    split
    · rfl
    next hac =>
      rw [Expr.eval, Bool.not_eq_true', ← Bool.not_eq_true, eval_fieldEq]
      exact fun he => hac (hi a c he.symm)

/-- Only `tag,p,q,a,b` are enumerated. The N table entries use pairwise tests. -/
def goodRow (m n N i : Nat) : Expr :=
  header m n N i fun r =>
    if r.tag = 12 then
      .and (.lit (decide (r.q = 0 ∧ r.a = 0 ∧ r.b = 0))) (permImages m n N i)
    else .and (.lit (checkSmall m r)) (zeroImages m n N i)

theorem eval_goodRow (b : Data m n N) (i : Fin n) :
    (goodRow m n N i.val).eval b.env = true ↔ Good m (record b i) := by
  rw [goodRow, eval_header b i]
  split
  next ht => rw [Expr.eval, Bool.and_eq_true, Expr.eval, decide_eq_true_eq, eval_permImages b i,
    perm_iff (r := record b i) ht]; rfl
  next ht => rw [Expr.eval, Bool.and_eq_true, Expr.eval, eval_zeroImages b i,
    other_iff (r := record b i) ht]

def syntaxTest (m n N : Nat) : Expr :=
  .and (.lit (decide (3 ≤ N))) (allFin n fun i => goodRow m n N i.val)

theorem eval_syntaxTest (b : Data m n N) :
    (syntaxTest m n N).eval b.env = true ↔
      3 ≤ N ∧ ∃ ds, Reads b ds ∧ ∀ i, (ds i).paramsOK := by
  simp only [syntaxTest, Expr.eval, Bool.and_eq_true, decide_eq_true_eq, eval_allFin, eval_goodRow]
  apply and_congr_right
  intro _
  constructor
  · intro h
    have hc : Complete b := by
      intro i
      obtain ⟨g, he, ha, _⟩ := h i
      exact Option.isSome_iff_exists.mpr ⟨g, Record.decode_iff.mpr ⟨he, ha⟩⟩
    refine ⟨build b hc, reads_build _ _, ?_⟩
    intro i
    obtain ⟨g, he, ha, hp⟩ := h i
    have e := Option.some.inj ((Record.decode_iff.mpr ⟨he, ha⟩).symm.trans
      (Record.decode_iff.mpr (reads_build b hc i)))
    exact e ▸ hp
  · rintro ⟨ds, h, hp⟩ i
    exact ⟨ds i, (h i).1, (h i).2, hp i⟩

theorem syntax_of_decode {b : Data m n N} {ds : Rows n N} (h : decode b = some ds) :
    (syntaxTest m n N).eval b.env = true := by
  obtain ⟨hr, hN, ht⟩ := decode_iff.mp h
  refine (eval_syntaxTest b).mpr ⟨hN, ds, hr, fun i => ?_⟩
  have hm : ds i ∈ List.ofFn ds := List.mem_ofFn.mpr ⟨i,rfl⟩
  obtain ⟨pre, post, he⟩ := List.append_of_mem hm
  exact (ht pre (ds i) post he).2.2.2.1

#print axioms eval_permImages
#print axioms eval_syntaxTest
#print axioms syntax_of_decode

end CCV.Encoding.Extra.Mixed
