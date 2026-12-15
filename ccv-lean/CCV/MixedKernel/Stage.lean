import CCV.MixedKernel.Row
import CCV.MixedBridge.Bank

namespace CCV.MixedKernel
open CCV.Sharing CCV.MixedCoefficients CCV.MixedSchedule
open CCV.Slots.Mix (Node)
open CCV.MixedBridge (lane lane_lt rowWords wordsIn precision)

/-- The numeric builder has no record table, stage, order or unknown index
    as input. `src` is a group of k+1 already available word buses. -/
def stageB (P k : Nat) (src : Nat → Bus) :=
  rowB (precision P k) (width P (k+1)) k (bits P (k+1)) src

def stageN (P k : Nat) := rowN (precision P k) k
def stageD (P k : Nat) := rowD (precision P k) k

@[simp] theorem stage_size (P k : Nat) (src : Nat → Bus) (s : Nat) :
    (stageB P k src s).size = stageN P k := row_size ..

variable {P k i a j t c : Nat} {hn : 3 ≤ k+1} {rs : List (Node (k+1))}
  {f : Tape P (k+1)} {v : Trace} {ρ : Env} {s d : Nat} {src : Bus}

def parent (f : Tape P (k+1)) (a : Nat) : FMat (k+1) :=
  MixedCoefficients.load (bits P (k+1)) (rowWords f a)

def parentWords (P k a : Nat) (src : Bus) : Nat → Bus :=
  fun c => wordsIn (width P (k+1)) src (lane k a c)

theorem words_at (hf : Route.TapeWires v ρ s d f src) (ha : a < pad P) :
    WordsAt v ρ s d (width P (k+1)) (parentWords P k a src) (rowWords f a) := by
  have h := MixedBridge.rep_words hf
  exact ⟨h _ (lane_lt ha (Nat.succ_pos k)), fun i => h _ (lane_lt ha (Nat.succ_lt_succ i.isLt))⟩

theorem stage_spec {u : Nat → Bus} (hp : rs.length ≤ pad P)
    (hs : AtStage hn P j rs (MixedSchedule.load f)) (ha : a < rs.length)
    (hu : WordsAt v ρ s d (width P (k+1)) u (rowWords f a)) :
    Spec v s (stageB P k u) (stageN P k) (fun o =>
      TableAt v ρ (s+stageN P k) (d+stageD P k) (precision P k) o (parent f a)) := by
  have hold := MixedBridge.row_stored f (Nat.lt_of_lt_of_le ha hp)
  have hw : entryBits k (bits P (k+1)) (width P (k+1)) (stages P) ≤ precision P k := Nat.le_refl _
  have ht := (fits_entries hw).parent
  have hW : width P (k+1) ≤ precision P k + 2 := by unfold loadBits at ht; omega
  exact row_spec hn hw (Nat.succ_pos _) hW hold hu (stage_divisors hs ha hold)

/-- Specialize to a fixed old parent in a flat tape. This only aliases
    already available wires. No data-dependent parent selection occurs. -/
def tapeB (P k a : Nat) (src : Bus) := stageB P k (parentWords P k a src)

@[simp] theorem tape_size (P k a : Nat) (src : Bus) (s : Nat) :
    (tapeB P k a src s).size = stageN P k := stage_size ..

theorem tape_spec (hp : rs.length ≤ pad P) (hs : AtStage hn P j rs (MixedSchedule.load f))
    (ha : a < rs.length) (hf : Route.TapeWires v ρ s d f src) :
    Spec v s (tapeB P k a src) (stageN P k) (fun o =>
      TableAt v ρ (s+stageN P k) (d+stageD P k) (precision P k) o (parent f a)) :=
  stage_spec hp hs ha (words_at hf (Nat.lt_of_lt_of_le ha hp))

def fractionSlice (R : MixedSeries.System MixedSeries.Fraction) (r : Nat) : FSlice :=
  ⟨R.u r, R.A r, R.Q r⟩

theorem flat_eq (hi : i < pad P) (hc : c < k+1) (hr : rs[i]? = some (.un .inv a))
    (j t : Nat) (f : Tape P (k+1)) :
    fractionSlice (MixedBridge.entries P k j rs f) (MixedTensor.start (pad P) k t i + c) =
      row j (parent f) (pad P) t i c (some (.un .inv a)) := by
  change MixedCoefficients.entries (bits P (k+1)) j (pad P) (rowWords f) (fun l => rs[l]?)
    (MixedTensor.start (pad P) k t i + c) = _
  rw [MixedCoefficients.entries, MixedTensor.onFlat_at _ hi hc, hr]
  rfl

/-- A single table recovers every order and output coordinate of this
    inverse row in the actual integer tick's fraction system. -/
def InverseAt (v : Trace) (ρ : Env) (s d j i a : Nat) (rs : List (Node (k+1)))
    (f : Tape P (k+1)) (o : Table k) : Prop :=
  ∀ t c, c < k+1 → SliceAt v ρ s d (precision P k) o (pad P) t a i c
    (fractionSlice (MixedBridge.entries P k j rs f) (MixedTensor.start (pad P) k t i + c))

theorem TableAt.inverse {o : Table k} (h : TableAt v ρ s d (precision P k) o (parent f a))
    (hi : i < pad P) (hr : rs[i]? = some (.un .inv a)) (j : Nat) :
    InverseAt v ρ s d j i a rs f o := by
  intro t c hc
  rw [flat_eq hi hc hr]
  exact h.row hi j t c

theorem inverse_spec (hp : rs.length ≤ pad P) (hs : AtStage hn P j rs (MixedSchedule.load f))
    (hr : rs[i]? = some (.un .inv a)) (hf : Route.TapeWires v ρ s d f src) :
    Spec v s (tapeB P k a src) (stageN P k) (fun o =>
      InverseAt v ρ (s+stageN P k) (d+stageD P k) j i a rs f o) := by
  have hi := (List.getElem?_eq_some_iff.mp hr).1
  have ha := hs.topo i _ hr a (by simp [Lift.Row.refs])
  exact (tape_spec hp hs (Nat.lt_trans ha hi) hf).map fun _ h =>
    h.inverse (Nat.lt_of_lt_of_le hi hp) hr j

#print axioms stage_spec
#print axioms tape_spec
#print axioms flat_eq
#print axioms inverse_spec

end CCV.MixedKernel
