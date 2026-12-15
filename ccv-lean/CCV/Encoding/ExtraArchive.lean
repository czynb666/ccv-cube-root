import CCV.Encoding.ExtraNamed

namespace CCV.Encoding.Extra.Named

variable {m w n s : Nat} {b : Data m w n} {d : Task m w n}

def Task.column (d : Task m w n) (p : Nat) : Nat :=
  if p = 0 then d.time.val else if p = 1 then d.wire.val else
  if h : p - 2 < w then d.source ⟨p - 2, h⟩ else
  if h : p - (2 + w) < n then (d.pair ⟨_, h⟩).1.val else
  if h : p - (2 + w + n) < n then (d.pair ⟨_, h⟩).2.val else 0

def encode (x : Fin m → Bool) (d : Task m w n) : Data m w n :=
  pack (size m w n) (2 + w + n + n) x d.column

theorem reads_encode (x : Fin m → Bool) (d : Task m w n) : Reads (encode x d) d := by
  have field {p a : Nat} (hp : p < 2 + w + n + n) (ha : a ≤ m + w + n)
      (he : d.column p = a) : (encode x d).field p = a := by
    exact (field_pack x d.column hp (by rw [he]; exact fits ha)).trans he
  refine ⟨field (by omega) (by omega) (by simp [Task.column]),
    field (by omega) (by omega) (by simp [Task.column]), ?_, ?_⟩
  · intro i
    apply field (by omega) (by omega)
    simp [Task.column, Task.source, show 2+i.val ≠ 1 by omega]
  · intro j
    constructor
    · apply field (by unfold left; omega) (by omega)
      unfold left Task.column
      rw [ite_eq_right (by omega), ite_eq_right (by omega), dite_eq_right (by omega),
        dite_eq_left (by omega)]
      simp
    · apply field (by unfold right; omega) (by omega)
      unfold right Task.column
      rw [ite_eq_right (by omega), ite_eq_right (by omega), dite_eq_right (by omega),
        dite_eq_right (by omega), dite_eq_left (by omega)]
      simp

theorem decode_encode (x : Fin m → Bool) (d : Task m w n) (s : Nat) :
    decode s (encode x d) = if Model.Named.count d.steps ≤ s then some d else none := by
  have h := reads_encode x d
  split
  · exact decode_iff.mpr ⟨h, ‹_›⟩
  · exact reject_iff.mpr (.inr (by rw [h.count]; omega))

/-- The evaluator executes the whole compiled network, then looks up one archived slot. -/
def answer (s : Nat) (b : Data m w n) : Option Bool := do
  let d ← decode s b
  let a ← Model.bRun b.input d.gates
  a.out (d.loc d.time.val d.wire)

theorem archive (h : decode s b = some d) :
    d.gates.length = w + charge b n ∧ d.gates.countP Model.BGate.isCmp = charge b n ∧
    charge b n ≤ s ∧ ∃ a, Model.bRun b.input d.gates = some a ∧ a.time = d.gates.length ∧
      ∀ t i, d.loc t i < 2 * (w + s) ∧ a.out (d.loc t i) = some (d.state b.input t i) := by
  obtain ⟨hr, hc⟩ := decode_iff.mp h
  obtain ⟨a, ha, ht, hv⟩ := Model.Named.all_queries b.input d.source d.steps
  rw [hr.count, Task.gates, Model.Named.compile_length, Model.Named.compile_count]
  refine ⟨rfl, rfl, hc, a, ha, ht, fun t i => ⟨?_, hv t i⟩⟩
  have hp := (Model.Named.bounds d.source d.steps).2.2 t i
  rw [Model.Named.compile_length] at hp
  unfold Task.loc
  omega

theorem answer_of_decode (h : decode s b = some d) :
    answer s b = some (d.state b.input d.time.val d.wire) := by
  obtain ⟨_, _, _, a, ha, _, hv⟩ := archive h
  simp only [answer, h, Option.bind_eq_bind, Option.bind_some, ha]
  exact (hv _ _).2

theorem answer_none_iff : answer s b = none ↔ ¬ Ranges b ∨ s < charge b n := by
  rw [← reject_iff]
  cases h : decode s b with
  | none => simp [answer, h]
  | some d => simp [answer_of_decode h]

theorem answer_encode (x : Fin m → Bool) (d : Task m w n) (s : Nat) :
    answer s (encode x d) = if Model.Named.count d.steps ≤ s then
      some (Model.Named.run (fun i => x (d.src i)) (d.steps.take d.time.val) d.wire) else none := by
  have hd := decode_encode x d s
  split
  next hc =>
    rw [ite_eq_left hc] at hd
    rw [answer_of_decode hd]
    simp [Task.state, encode, input_pack, Task.source, extend]
  next hc =>
    rw [ite_eq_right hc] at hd
    simp [answer, hd]

#print axioms decode_encode
#print axioms archive
#print axioms answer_none_iff
#print axioms answer_encode

end CCV.Encoding.Extra.Named
