import CCV.Slots.UnitRows

namespace CCV.Slots.Mix

open CCV.Ball CCV.Spin CCV.Lift CCV.Lift.Mixed CCV.Model

variable {n : Nat} {hn : 3 ≤ n} {rs ts : List (Node n)} {ρ : Nat → Option Nat}

def UnitRows (hn : 3 ≤ n) (rs : List (Node n)) : Prop :=
  ∀ (i : Nat) q, rs[i]? = some q → legal q ∧ ∃ A,
    read (unitAlg hn) rs i = some A ∧ Small hn A

theorem UnitRows.snoc (h : UnitRows hn rs) (q : Node n) (hq : legal q) {A : Mat n}
    (hv : q.eval (unitAlg hn) (read (unitAlg hn) rs) = some A) (ha : Small hn A) :
    UnitRows hn (rs ++ [q]) := by
  intro i u hi
  by_cases hb : i < rs.length
  · rw [List.getElem?_append_left hb] at hi
    obtain ⟨hl, a, e, hs⟩ := h i u hi
    exact ⟨hl, a, (read_snoc_old _ _ hb).trans e, hs⟩
  · have ht := (List.getElem?_eq_some_iff.mp hi).1
    simp only [List.length_append, List.length_singleton] at ht
    have : i = rs.length := by omega
    subst i
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hi
    cases Option.some.inj hi
    exact ⟨hq, A, (read_snoc _ _ _).trans hv, ha⟩

def Ones (hn : 3 ≤ n) (ρ : Nat → Option Nat) (rs : List (Node n)) (ps : List Nat) :=
  Inputs (unitAlg hn) ρ rs (fun _ => some (scalar 1)) ps

theorem Checked.flatten {u : Expr (lang n)} {A : Mat n} (h : Checked hn u A)
    (hr : UnitRows hn rs) (hp : Ones hn ρ rs u.refs) :
    UnitRows hn (u.flatten ρ rs).1 ∧ (u.flatten ρ rs).2 < (u.flatten ρ rs).1.length ∧
    read (unitAlg hn) (u.flatten ρ rs).1 (u.flatten ρ rs).2 = some A := by
  induction h generalizing rs with
  | port p =>
    obtain ⟨i, hi,hb,he⟩ := hp p (by simp [Expr.refs])
    simp only [Expr.flatten, hi, Option.getD_some]; exact ⟨hr,hb,he⟩
  | src b eq =>
    have e : (Row.src (l := lang n) b).eval (unitAlg hn) (read (unitAlg hn) rs) =
        some (scalar 1) := congrArg some eq
    exact ⟨hr.snoc _ (by cases b <;> trivial) e (small_one hn), by simp [Expr.flatten],
      (read_snoc _ _ _).trans e⟩
  | @unary u X Y o _ ok eq hs ih =>
    obtain ⟨ht,_,he⟩ := ih hr hp
    let t := u.flatten ρ rs
    have e : (Row.un (l := lang n) o t.2).eval (unitAlg hn) (read (unitAlg hn) t.1) = some Y := by
      exact (congrArg (Option.map ((unitAlg hn).un o)) he).trans (congrArg some eq)
    exact ⟨ht.snoc _ (ok _) e hs, by simp [Expr.flatten], (read_snoc _ _ _).trans e⟩
  | @binary u v X Y Z o _ _ eq hs iu iv =>
    have hu : Ones hn ρ rs u.refs := fun p h => hp p (List.mem_append.mpr (.inl h))
    have hv : Ones hn ρ rs v.refs := fun p h => hp p (List.mem_append.mpr (.inr h))
    let t := u.flatten ρ rs
    let w := v.flatten ρ t.1
    obtain ⟨ht,bt,et⟩ := iu hr hu
    obtain ⟨hw,_,ew⟩ := iv ht (Inputs.extend hv (u.flatten_prefix ρ rs))
    have et' : read (unitAlg hn) w.1 t.2 = some X := (v.flatten_old ρ t.1 _ bt).trans et
    have e : (Row.bin (l := lang n) o t.2 w.2).eval (unitAlg hn) (read (unitAlg hn) w.1) = some Z := by
      change read (unitAlg hn) w.1 w.2 = some Y at ew
      change (read (unitAlg hn) w.1 t.2).bind (fun a =>
        (read (unitAlg hn) w.1 w.2).map ((unitAlg hn).bin o a)) = some Z
      rw [et', Option.bind_some, ew, Option.map_some, eq]
    exact ⟨hw.snoc _ (by trivial) e hs, by simp [Expr.flatten], (read_snoc _ _ _).trans e⟩

def AtOne (hn : 3 ≤ n) (rs : List (Node n)) (p : Option Nat) :=
  ∀ i, p = some i → i < rs.length ∧ read (unitAlg hn) rs i = some (scalar 1)

theorem AtOne.extend {p : Option Nat} (h : AtOne hn rs p) (he : rs <+: ts) : AtOne hn ts p := by
  intro i hi; obtain ⟨hb,hv⟩ := h i hi
  exact ⟨Nat.lt_of_lt_of_le hb he.length_le, (read_prefix _ he hb).trans hv⟩

theorem side_flatten {u : Option (Expr (lang n))} (h : CheckedSide hn u) (hr : UnitRows hn rs)
    (hp : Ones hn ρ rs (u.elim [] Expr.refs)) :
    UnitRows hn (appendOne u ρ rs).1 ∧ AtOne hn (appendOne u ρ rs).1 (appendOne u ρ rs).2 := by
  cases u with
  | none => exact ⟨hr,fun _ he => by cases he⟩
  | some u =>
    obtain ⟨ht,hb,he⟩ := Checked.flatten (u := u) (A := scalar 1) h hr hp
    refine ⟨ht,?_⟩; intro i hi; cases Option.some.inj hi; exact ⟨hb,he⟩

structure UnitNet (hn : 3 ≤ n) (N : Net (lang n)) : Prop where
  rows : UnitRows hn N.rows
  ports : ∀ p, AtOne hn N.rows (N.ports.out p)

theorem UnitNet.append {N : Net (lang n)} (h : UnitNet hn N) (ps : List Nat) (b : Block (lang n))
    (hl : CheckedSide hn b.1) (hr : CheckedSide hn b.2) (hp : Ones hn N.ports.out N.rows b.refs) :
    UnitNet hn (N.append ps b) := by
  have l : Ones hn N.ports.out N.rows (b.1.elim [] Expr.refs) :=
    fun p hg => hp p (List.mem_append.mpr (.inl hg))
  have r : Ones hn N.ports.out N.rows (b.2.elim [] Expr.refs) :=
    fun p hg => hp p (List.mem_append.mpr (.inr hg))
  obtain ⟨lt,left⟩ := side_flatten hl h.rows l
  obtain ⟨rt,right⟩ := side_flatten hr lt (Inputs.extend r (appendOne_prefix b.1 _ _))
  refine ⟨rt,?_⟩
  intro p
  simp only [Net.append, Store.push]
  split
  · exact left.extend (appendOne_prefix b.2 _ _)
  · split
    · exact right
    · exact (h.ports p).extend (b.flatten_prefix _ _)

theorem unit_net (hn : 3 ≤ n) {x : Nat → Bool} {gs : List (Gate n)} {s : Store (Val n)}
    (tr : (mixed n x).Trace gs s) : UnitNet hn (net x gs) := by
  induction tr with
  | empty =>
    constructor
    · intro i _ e; change ([] : List (Node n))[i]? = some _ at e; simp at e
    · intro _ _ e; cases e
  | @snoc pre u g z tr e ih =>
    have ok := checked_emit hn x g (w := u.out) (z := z) e.result
    rw [net, compile_snoc]
    apply ih.append _ _ ok.1 ok.2
    have hc := (template n x).realize (unitAlg hn) tr
    intro p hp
    obtain ⟨a,ha⟩ := (e.live p ((template n x).scope g p hp)).1
    obtain ⟨i,hi,hb,_⟩ := (hc.port p).address ha
    exact ⟨i,hi,hb,(ih.ports p i hi).2⟩

theorem admissible (hn : 3 ≤ n) {x : Nat → Bool} {gs : List (Gate n)} {s : Store (Val n)}
    (ok : run x gs = some s) : Legal (net x gs).rows ∧ Spectra hn 1 (net x gs).rows 4 := by
  have h := (unit_net hn (run_iff_trace.mp ok)).rows
  refine ⟨fun i q hq => (h i q hq).1, ?_⟩
  intro i hi
  obtain ⟨_, A, e, ha⟩ := h i _ (List.getElem?_eq_getElem hi)
  have he := read_exact hn 1 (wiring ok).1 hi
  rw [Option.some.inj (he.symm.trans e)]
  exact ha

#print axioms Checked.flatten
#print axioms UnitNet.append
#print axioms unit_net
#print axioms admissible

end CCV.Slots.Mix
