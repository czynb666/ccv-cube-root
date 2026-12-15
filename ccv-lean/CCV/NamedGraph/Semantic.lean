import CCV.NamedGraph.Translate
import CCV.Model.Archive

namespace CCV.NamedGraph

open Encoding Encoding.Extra Encoding.Extra.Named Model Words

variable {m w n s : Nat} {b : Data m w n} {d : Task m w n}

def desc (b : Data m w n) :=
  List.ofFn fun j : Fin (length m w n) => (description m w n j.val).eval b.env

def ext (b : Data m w n) := List.ofFn b.assignment

def padded (d : Task m w n) := d.gates ++ List.replicate (rows w n - d.gates.length) BGate.pad

theorem ext_input (b : Data m w n) : codeInput (ext b) = b.input := by
  funext j
  by_cases hj : j < m
  · simp [codeInput, ext, hj, Tape.assignment]
  · simp [codeInput, ext, hj, Tape.input]

theorem ext_length (b : Data m w n) : (ext b).length = m := List.length_ofFn

theorem named_env (b : Data m w n) : codeInput (List.ofFn b.bits) = b.env := by
  funext i
  by_cases hi : i < tape m w n
  · unfold tape at hi
    simp [codeInput, Tape.env, Encoding.Extra.extend, hi]
  · unfold tape at hi
    simp [codeInput, Tape.env, Encoding.Extra.extend, hi]

theorem rows_bound (d : Task m w n) : d.gates.length ≤ rows w n := by
  simpa only [rows, Task.steps_length, Task.gates] using (Model.Named.bounds d.source d.steps).1

theorem loc_bound (d : Task m w n) (t : Nat) (i : Fin w) :
    d.loc t i < 2 * rows w n :=
  Nat.lt_of_lt_of_le ((Model.Named.bounds d.source d.steps).2.2 t i)
    (Nat.mul_le_mul_left 2 (rows_bound d))

private theorem compile_inputs {src : Fin w → Nat} (hs : ∀ i, src i < m)
    (cs : List (Fin w × Fin w)) : ∀ a, BGate.input a ∈ Model.Named.compile src cs → a < m := by
  induction cs using Model.Named.snocInduction with
  | nil =>
    intro a ha
    rw [Model.Named.compile_initial, List.mem_map] at ha
    obtain ⟨v,hv,e⟩ := ha
    cases e
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
    exact hs i
  | snoc cs g ih =>
    intro a ha
    rw [Model.Named.compile_snoc, List.mem_append] at ha
    rcases ha with h | h
    · exact ih a h
    · unfold Model.Named.emit at h
      split at h <;> simp at h

theorem pad_inputs (d : Task m w n) : Inputs m (padded d) := by
  intro i a h
  have e := List.mem_iff_getElem?.mpr ⟨i,h⟩
  rw [padded, List.mem_append] at e
  rcases e with h | h
  · exact compile_inputs (src := d.source) (fun j => (d.src j).isLt) d.steps a h
  · simp at h

theorem pad_count (d : Task m w n) : (padded d).countP BGate.isCmp = Model.Named.count d.steps := by
  have zero (k : Nat) : (List.replicate k BGate.pad).countP BGate.isCmp = 0 := by
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, BGate.isCmp, ih]
  rw [padded, List.countP_append, zero, Nat.add_zero, Task.gates, Model.Named.compile_count]

theorem pad_run (d : Task m w n) (x : Nat → Bool) :
    ∃ u, bRun x (padded d) = some u ∧ ∀ t i, u.out (d.loc t i) = some (d.state x t i) := by
  obtain ⟨u,hu,ht,hv⟩ := Model.Named.all_queries x d.source d.steps
  have hl := (bRun_iff_legal x _).mp ⟨u,hu⟩
  have lp (k : Nat) : Legal (d.gates ++ List.replicate k BGate.pad) := by
    induction k with
    | zero => simpa [Task.gates] using hl
    | succ k ih =>
      rw [List.replicate_succ', ← List.append_assoc, legal_snoc]
      simp [ih, BGate.refs]
  obtain ⟨v,hh⟩ := (bRun_iff_legal x (padded d)).mpr (lp _)
  refine ⟨v,hh,fun t i => ?_⟩
  have hp := (Model.Named.bounds d.source d.steps).2.2 t i
  rw [Model.Named.compile_length, ← ht] at hp
  exact (bRun_history hu hh hp).trans (hv t i)

theorem decode_desc (h : Reads b d) :
    decodeBits (bits m w n) (rows w n) (desc b) = some (padded d) := by
  have hm : m < 2 ^ size m w n := fits (by omega)
  have hr : rows w n < 2 ^ size m w n := fits (by unfold rows; omega)
  have hw : payloadWidth (rows w n) m ≤ bits m w n := by
    rw [payloadWidth_le_iff, bits, Nat.pow_succ]
    omega
  have hl : (padded d).length = rows w n := by
    rw [padded, List.length_append, List.length_replicate, Nat.add_sub_of_le (rows_bound d)]
  obtain ⟨u,hu,_⟩ := pad_run d b.input
  have legal := (bRun_iff_legal b.input _).mp ⟨u,hu⟩
  have fh := Fits.of_topological (Nat.le_of_eq hl) hw (pad_inputs d) legal.ref_lt
  have hd := decodeNet_encodeNet_padded (w := bits m w n)
    (gs := d.gates) (fun g hg => fh g (List.mem_append_left _ hg)) (rows_bound d)
  rw [decodeBits, ite_eq_left (show (desc b).length = rows w n * stride (bits m w n) from
    List.length_ofFn)]
  refine decodeNet_iff_bits.mpr ⟨hl,fh,?_⟩
  intro j hj
  rw [padded, (decodeNet_iff_bits.mp hd).2.2 j hj, ← description_eval h]
  change j < length m w n at hj
  simp [desc, codeInput, hj]

open SeriesDag.Encoded

def core (m w n s : Nat) := graph (bits m w n) (rows w n) m s
def port (m w n s : Nat) := values (bits m w n) (rows w n) m s
def cost (m w n s : Nat) := depthBound (bits m w n) (rows w n) m s

theorem port_bound (m w n s p : Nat) (hp : p < 2 * rows w n) :
    port m w n s p < (core m w n s).size ∧
    (core m w n s).depth (port m w n s p) ≤ cost m w n s :=
  (graph_outputs (bits m w n) (rows w n) m s).2.2 p hp

/-- The same graph answers every historical query on a legal named tape. -/
theorem port_eval (h : decode s b = some d) (t : Nat) (i : Fin w) :
    (core m w n s).eval (desc b ++ ext b) (port m w n s (d.loc t i)) = d.state b.input t i := by
  obtain ⟨hr,hc⟩ := decode_iff.mp h
  obtain ⟨u,hu,hv⟩ := pad_run d b.input
  have hx := pad_inputs d
  rw [← ext_input b] at hu
  have hin : Inputs (ext b).length (padded d) := by rw [ext_length]; exact hx
  have step := (compiled (cap := s) (decode_desc hr) hin hu (by rw [pad_count]; exact hc)).2.2
    (d.loc t i) (loc_bound d _ _)
  rw [ext_length, hv] at step
  exact step

#print axioms pad_run
#print axioms decode_desc
#print axioms port_eval

end CCV.NamedGraph
