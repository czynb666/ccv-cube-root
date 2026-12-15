import CCV.MixedOut.Archive

namespace CCV.MixedOut

open Sharing
open Model (Val)
open Encoding.Extra.Mixed (Data execute)

variable {n m P p z d : Nat} {v : Trace} {ρ : Env} {r : Archive n} {b : Data m P n}

theorem Reports.mono {z' d' : Nat} (h : Reports v ρ z d b r) (hz : z ≤ z') (hd : d ≤ d') :
    Reports v ρ z' d' b r := by
  obtain ⟨y,hr,he⟩ := h
  exact ⟨y,⟨hr.flag.mono hz hd, fun i hi => (hr.port i hi).mono hz hd⟩,he⟩

def answer (b : Data m P n) (p : Nat) (u : Val n) : Bool :=
  decide ((execute b).bind (fun s => s.out p) = some u)

theorem answer_iff (b : Data m P n) (p : Nat) (u : Val n) :
    answer b p u = true ↔ ∃ s, execute b = some s ∧ s.out p = some u := by
  rw [answer, decide_eq_true_eq, Option.bind_eq_some_iff]

/-- Both views use the same readout. The optional mask costs one extra
    AND per nonempty label, to match the reject-as-false convention. -/
structure Output (n : Nat) where
  raw : Archive n
  line : Nat → Val n → Nat

structure OutputWires (v : Trace) (ρ : Env) (z d : Nat) (b : Data m P n) (w : Output n) : Prop where
  raw : Reports v ρ z d b w.raw
  line : ∀ p, p < 2*P → ∀ u, Bit v ρ z d (w.line p u) (.lit (answer b p u))

private def candidate (n : Nat) : Nat → Val n
  | 0 => .bit false
  | 1 => .bit true
  | 2 => .plane .bot
  | 3 => .plane .top
  | i+4 => if h : i < n then .plane (.atom ⟨i,h⟩) else .bit false

private def column : Val n → Fin (n+4)
  | .bit false => ⟨0,by omega⟩
  | .bit true => ⟨1,by omega⟩
  | .plane .bot => ⟨2,by omega⟩
  | .plane .top => ⟨3,by omega⟩
  | .plane (.atom i) => ⟨i.val+4,by omega⟩

private theorem candidate_column (u : Val n) : candidate n (column u) = u := by
  rcases u with (_ | _) | (_ | i | _) <;> try rfl
  change candidate n (i.val+4) = _
  rw [candidate, dite_eq_left i.isLt]

private def maskedRow (r : Archive n) (p : Nat) : Build (Val n → Nat) := fun z =>
  ⟨n+4, fun i => .bin .and r.flag ((r.row p).value (some (candidate n i))),
    fun u => z + (column u).val⟩

private theorem maskedRow_spec (h : Reports v ρ z d b r) (hp : p < 2*P) :
    Spec v z (maskedRow r p) (n+4) fun l => ∀ u,
      Bit v ρ (z+(n+4)) (d+1) (l u) (.lit (answer b p u)) := by
  intro e
  have hv := h.value_iff hp
  obtain ⟨_,hr,_⟩ := h
  have leg : Safe z (maskedRow r p z) := by
    intro i _
    have a := (hr.port p hp).value (some (candidate n i))
    exact And.intro (Nat.lt_of_lt_of_le hr.flag.lt (Nat.le_add_right z i))
      (Nat.lt_of_lt_of_le a.lt (Nat.le_add_right z i))
  refine ⟨rfl,leg,?_⟩
  intro u
  have hi := (column u).isLt
  have he := e _ hi hi (leg _ hi)
  simp only [Eqn, maskedRow, Replay.Gate.fold, Replay.Op.eval, candidate_column] at he
  refine ⟨Nat.add_lt_add_left hi z,he.1.trans ?_,Nat.le_trans (Nat.le_of_eq he.2) ?_⟩
  · exact Bool.eq_iff_iff.mpr ((hv (some u)).trans (answer_iff b p u).symm)
  · exact Nat.succ_le_succ (Nat.max_le.mpr ⟨hr.flag.depth,((hr.port p hp).value (some u)).depth⟩)

def maskN (P n : Nat) := 2*P * (n+4)
def maskB (P : Nat) (r : Archive n) : Build (Output n) :=
  seqB (parB (2*P) (n+4) (maskedRow r)) fun lines => pureB ⟨r,lines⟩

theorem mask_spec (h : Reports v ρ z d b r) :
    Spec v z (maskB P r) (maskN P n) (OutputWires v ρ (z+maskN P n) (d+1) b) := by
  let Q (i : Nat) (l : Val n → Nat) := ∀ u, Bit v ρ (z+maskN P n) (d+1) (l u) (.lit (answer b i u))
  refine Spec.seq (m := 0) (Spec.par Q ?_) ?_
  · intro i hi
    have hl := h.mono (Nat.le_add_right z (i*(n+4))) (Nat.le_refl d)
    refine (maskedRow_spec hl hi).map ?_
    intro _ hw u
    apply (hw u).mono _ (Nat.le_refl _)
    rw [Nat.add_assoc, ← Nat.succ_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _
  · exact fun _ hl => Spec.pure ⟨h.mono (Nat.le_add_right ..) (Nat.le_succ _),hl⟩

#print axioms answer_iff
#print axioms mask_spec

end CCV.MixedOut
