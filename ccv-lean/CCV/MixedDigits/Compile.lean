import CCV.MixedDigits.Rows
import CCV.MixedDigits.Select
import CCV.MixedStatic.Compile

namespace CCV.MixedDigits
open MixedStatic MixedCoefficients MixedClear MixedSeries Sharing Words
open MixedBridge (precision)
open MixedSchedule (pad stages variables)
open MixedInput (inputs assembled ok)
open MixedSchedule.Route (PanelWires)
open Encoding.Extra.Mixed (Data)
open Dictionary (radix count recover readB)

variable {m P k j z d W B l : Nat} {v : Trace} {b : Data m P (k+1)}
    {raw : Bus} {panel : RowLayout.Grid} {a : Bank}

def empty (den : Bool) (l : Nat) := if den then (1 : Nat).testBit l else false

theorem empty_eq (P k j p : Nat) (F : Field) (den : Bool) (hl : l < precision P k + 2) :
    empty den l = query P k j p F den l none := by
  have he : query P k j p F den l none = digit (precision P k) fzero den l := by cases F <;> rfl
  rw [he]
  cases den with
  | false =>
    change false = (BitVec.ofInt (precision P k + 2) 0).toNat.testBit l
    simp
  | true =>
    change (1 : Nat).testBit l = (BitVec.ofNat (precision P k + 2) 1).toNat.testBit l
    rw [BitVec.toNat_ofNat, Nat.testBit_mod_two_pow, decide_eq_true hl, Bool.true_and]

def job (m P k p : Nat) (F : Field) (u : Nat) : Term (k+1) :=
  flat P p F (recover (F.probe k) (Fin.last k) (radix m P (k+1)) u)

def jobsN (m P k W : Nat) := count m P (k+1) * Term.cost W (k+1) levels
def jobsD (k W : Nat) := levels * Term.opD W (k+1)

/-- The address u ranges over structural alternatives. Each alternative has
    one pair of words shared by all bit probes and all records of this field. -/
def jobsB (m P k W : Nat) (a : Bank) (p : Nat) (F : Field) : Build (Nat → Port) :=
  parB (count m P (k+1)) (Term.cost W (k+1) levels) fun u =>
    Term.emit W a levels (job m P k p F u)

def Produced (v : Trace) (z d m P k j p : Nat) (F : Field) (out : Nat → Port) :=
  ∀ den l, l < precision P k + 2 → Dictionary.ValidBits v z d m P (F.probe k) (Fin.last k)
    (query P k j p F den l) (fun u => wire (out u) den l)

theorem jobs_spec {ρ : Env} (hn : 3 ≤ k+1) (hw : Term.limit (k+1) j levels ≤ W)
    (hB : precision P k ≤ W) (ha : Ready v ρ z d W (k+1) j a) (m p : Nat) (F : Field) :
    Spec v z (jobsB m P k W a p F) (jobsN m P k W)
      (Produced v (z+jobsN m P k W) (d+jobsD k W) m P k j p F) := by
  let pred := fun u r => Entry v ρ (z+jobsN m P k W) (d+jobsD k W) W r ((job m P k p F u).eval j)
  have h : Spec v z (jobsB m P k W a p F) (jobsN m P k W) (fun out =>
      ∀ u, u < count m P (k+1) → pred u (out u)) := by
    apply Spec.par pred
    intro u hu
    apply (Term.emit_spec hn hw (ha.mono (Nat.le_add_right z (u*Term.cost W (k+1) levels))
      (Nat.le_refl _)) (flat_valid hn P j p F _)).map
    exact fun _ h => h.mono (Mantissa.end_lane hu _ _) (Nat.le_refl _)
  apply h.map
  intro out ho den l hl u hu
  have hbit := entry_low (ho u hu) hB den hl
  rw [job, flat_query] at hbit
  exact ⟨hbit.eval, hbit.lt, hbit.depth⟩

def probesB (m P k : Nat) (raw : Bus) (panel : RowLayout.Grid) (p : Nat) (F : Field)
    (out : Nat → Port) :=
  pairBitsB (precision P k) (MixedProbe.cost m P (k+1)) fun den l =>
    readB m P (rowIndex P k p) (F.probe k) (Fin.last k) (empty den l) raw panel
      (fun u => wire (out u) den l)

theorem probes_spec (hb : ok b = true) (hj : j ≤ stages P)
    (hr : Rep v b.env z d (inputs m P (k+1)) raw Expr.var)
    (hp : PanelWires v b.env z d b panel) {p : Nat} {F : Field} {out : Nat → Port}
    (ho : Produced v z d m P k j p F out) :
    Spec v z (probesB m P k raw panel p F out) (entryN m P k) (fun r =>
      Entry v b.env (z+entryN m P k) (d+MixedProbe.delay m P (k+1)) (precision P k) r
        (F.read (staticSystem P k j (assembled b)) p)) := by
  obtain ⟨hpos,hsmall⟩ := field_bounds (MixedInput.accepted hb).2.1 hj (assembled b) p F
  refine pairBits_spec hpos hsmall ?_
  intro den l hl s hs
  rw [← query_eq]
  refine Dictionary.read_spec hb (query_local P k j p F den l) (empty_eq P k j p F den hl)
    (hr.mono hs (Nat.le_refl d)) (hp.mono hs (Nat.le_refl d)) ?_ _
  intro u hu
  obtain ⟨he,ht,hd⟩ := ho den l hl u hu
  exact ⟨he, Nat.lt_of_lt_of_le ht hs, hd⟩

def fieldN (m P k W : Nat) := jobsN m P k W + entryN m P k
def fieldD (m P k W : Nat) := jobsD k W + MixedProbe.delay m P (k+1)

def fieldB (m P k W : Nat) (raw : Bus) (panel : RowLayout.Grid) (a : Bank) (p : Nat) (F : Field) :=
  seqB (jobsB m P k W a p F) (probesB m P k raw panel p F)

theorem field_spec (hb : ok b = true) (hj : j ≤ stages P)
    (hr : Rep v b.env z d (inputs m P (k+1)) raw Expr.var)
    (hp : PanelWires v b.env z d b panel) (ha : Ready v b.env z d W (k+1) j a)
    (hw : Term.limit (k+1) j levels ≤ W) (hB : precision P k ≤ W) (p : Nat) (F : Field) :
    Spec v z (fieldB m P k W raw panel a p F) (fieldN m P k W) (fun r =>
      Entry v b.env (z+fieldN m P k W) (d+fieldD m P k W) (precision P k) r
        (F.read (staticSystem P k j (assembled b)) p)) := by
  rw [fieldB, fieldN, fieldD, ← Nat.add_assoc z, ← Nat.add_assoc d]
  refine Spec.seq (jobs_spec (MixedInput.accepted hb).2.1 hw hB ha m p F) ?_
  intro out ho
  exact probes_spec hb hj (hr.mono (Nat.le_add_right ..) (Nat.le_add_right ..))
    (hp.mono (Nat.le_add_right ..) (Nat.le_add_right ..)) ho

#print axioms jobs_spec
#print axioms probes_spec
#print axioms field_spec
end CCV.MixedDigits
