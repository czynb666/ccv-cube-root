import CCV.Sharing.BackendQuery
import CCV.Replay.Uniform

namespace CCV.Sharing
open Words Replay

variable {α : Type} {g : Gen} {params x : List Bool} {m n w space d u : Nat}

/-- Little-endian readout at actual DAG addresses, without evaluating a source word. -/
def busValue (D : Dag) (x : List Bool) (u : Nat) (a : Bus) : Nat :=
  val (D.eval x) u (fun i => .var (a i))

theorem Rep.busValue_eq {D : Dag} {ρ : Env} {b : Nat} {a : Bus} {y : Word}
    (h : Rep (dagTrace D x) ρ b d u a y) : busValue D x u a = val ρ u y := by
  unfold busValue
  induction u with
  | zero => rfl
  | succ u ih =>
    have he : D.eval x (a u) = (y u).eval ρ := (h u (Nat.lt_succ_self u)).eval
    rw [val, val, ih (h.take (Nat.le_succ u)), Expr.eval, he]

theorem fromInputs_word {p : Build Bus} {y : Word}
    (h : ∀ v, Rep v (inputEnv x) m 0 m id Expr.var →
      Spec v m p n (fun a => Rep v (inputEnv x) (m+n) d u a y)) :
    let D := fromInputs m p
    let out := (p m).out
    D.size = m+n ∧ Safe m (p m) ∧ busValue D x u out = val (inputEnv x) u y ∧
    ∀ i, i < u → out i < D.size ∧ D.eval x (out i) = (y i).eval (inputEnv x) ∧
      D.depth (out i) ≤ d := by
  obtain ⟨hn, hs, _, hr⟩ := fromInputs_spec
    (Q := fun v a => Rep v (inputEnv x) (m+n) d u a y) h
  refine ⟨hn, hs, hr.busValue_eq, ?_⟩
  intro i hi
  have bit := hr i hi
  exact ⟨Nat.lt_of_lt_of_le bit.lt (Nat.le_of_eq hn.symm), bit.eval, bit.depth⟩

theorem fromInputs_implements_iff {p : Build α} (hs : Safe m (p m)) :
    Implements g params (fromInputs m p) w space ↔
    m + (p m).size ≤ 2^w ∧ InputRuns g params w space m ∧ PackRuns g params w space m (p m) := by
  constructor
  · exact fun h => ⟨h.gates, (fromInputs_realizes_iff hs).mp h.generator⟩
  · exact fun ⟨hw, hr⟩ => ⟨hw, Nat.le_trans (Nat.le_add_right _ _) hw,
      (fromInputs_realizes_iff hs).mpr hr⟩

/-- One machine for all sizes, with Replay's canonical parameter tape and no data input. -/
theorem fromInputs_uniform_iff {M : Nat → Nat} {P : Nat → Build α} {k c : Nat}
    (hs : ∀ l, Safe (M l) (P l (M l))) :
    LogUniform g (fun l => fromInputs (M l) (P l)) k c ↔
    ∀ l, M l + (P l (M l)).size ≤ (l+2)^k ∧
      InputRuns g (parameter l) (k * sizeBits l) (c * sizeBits l) (M l) ∧
      PackRuns g (parameter l) (k * sizeBits l) (c * sizeBits l) (M l) (P l (M l)) := by
  constructor
  · exact fun h l => ⟨h.gates l, (fromInputs_realizes_iff (hs l)).mp (h.generate l)⟩
  · intro h
    exact ⟨fun l => (h l).1, fun l => Nat.le_trans (Nat.le_add_right _ _) (h l).1,
      fun l => (fromInputs_realizes_iff (hs l)).mpr (h l).2⟩

/-- The evaluator starts with the requested output address. Generating that address
    is separate from generating a gate tag or either of its parent addresses. -/
theorem fromInputs_run {p : Build Bus} {y : Word}
    (h : ∀ v, Rep v (inputEnv x) m 0 m id Expr.var →
      Spec v m p n (fun a => Rep v (inputEnv x) (m+n) d u a y))
    (hw : m+n ≤ 2^w) (hi : InputRuns g params w space m)
    (hp : PackRuns g params w space m (p m)) {i : Nat} (hbit : i < u) :
    let addr := word w ((p m).out i)
    let s := initial g addr
    let b := 4*d + (w + space)
    ∃ t, Run.iter (step params x) s t = some (final g addr ((y i).eval (inputEnv x))) ∧
      Run.peak (step params x) cost s t ≤ b ∧ workBits params x s t ≤ 9*b + 16 := by
  obtain ⟨hn, hs, _, bits⟩ := fromInputs_word h
  obtain ⟨hlt, he, hd⟩ := bits i hbit
  have impl : Implements g params (fromInputs m p) w space :=
    (fromInputs_implements_iff hs).mpr ⟨Nat.le_trans (Nat.le_of_eq hn) hw, hi, hp⟩
  rw [← he]
  exact impl.bounded x hlt hd

#print axioms Rep.busValue_eq
#print axioms fromInputs_word
#print axioms fromInputs_implements_iff
#print axioms fromInputs_uniform_iff
#print axioms fromInputs_run

end CCV.Sharing
