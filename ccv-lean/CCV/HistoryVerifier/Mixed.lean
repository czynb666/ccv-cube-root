import CCV.HistoryVerifier.MixedRead

namespace CCV.HistoryVerifier.Mixed
open Replay Generator FullGraph.Packet
open MixedRoots (Root scale)

/-- Transfer the actual sum of the five historical tape maxima to a
    live bound on every prefix, without using a separate runtime. -/
theorem live_le {f g : Gen} (p xs : List Bool) (s : Boot.Cfg f g) (t : Nat) :
    Run.peak (Boot.next p xs) Boot.live s t ≤ Boot.workspace p xs s t := by
  apply Run.peak_le_iff.mpr
  intro i hi u hu
  have each (z : Tape) := Run.le_peak (cost := Boot.height z) hi hu
  have a := each .root
  have b := each .main
  have c := each .aux
  have d := each .past
  have e := each .todo
  simp only [Boot.workspace, Boot.bits, Boot.live, cost, Boot.height, Tape.height,
    Tape.payload] at a b c d e ⊢
  omega

def device (e d m P k : Nat) : Device :=
  let z := pack m P k
  ⟨addressGen e d, gateGen e d, parameter z, wordFactor e d * sizeBits z,
    P*(k+1+3), MixedInput.inputs m P (k+1), .mixed (k+1)⟩

def factor (e d : Nat) := extra e d * 6 + 36*d
def work (e d m P k : Nat) := factor e d * FullGraph.order m P (k+1)

variable {e c d m P k : Nat}

private theorem bound (e d m P k : Nat) :
    extra e d * sizeBits (pack m P k) + 36*(d * FullGraph.order m P (k+1)) ≤ work e d m P k := by
  have h := Nat.le_trans (short m P k) (Nat.mul_le_mul_left 6 (FullGraph.log_le m P (k+1)))
  rw [work, factor, Nat.add_mul, Nat.mul_assoc (extra e d), Nat.mul_assoc 36]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _

def read (hn : 3 ≤ k+1) (e d m P : Nat) (xs : List Bool) (q : Root P (k+1)) :=
  (FullGraph.net hn e d m P).eval xs (q.locate (FullGraph.pins hn e d m P))

theorem implements (hn : 3 ≤ k+1) (hb : FullGraph.Budget e c) (hd : FullGraph.Depth c d)
    (m P : Nat) : (device e d m P k).Implements (legal m P (k+1)) (work e d m P k) := by
  intro xs len
  refine ⟨fun q => read hn e d m P xs (route P (k+1) q), ?_, ?_⟩
  · intro q hq
    have hreq : (device e d m P k).request q =
        word (wordFactor e d * sizeBits (pack m P k)) (request (route P (k+1) q)) :=
      congrArg (word _) (route_eq (P := P) (N := k+1) hq)
    rw [hreq]
    obtain ⟨t, ht, _, hw⟩ := (runs hn hb hd m (route P (k+1) q)).trace xs
    exact ⟨_, Run.of_iter ht (Nat.le_trans (live_le ..) (Nat.le_trans hw (bound e d m P k)))⟩
  · intro a
    apply legal_iff (r := read hn e d m P xs)
    intro q
    have h := correct hn hb hd (input m P (k+1) xs) q
    dsimp only at h
    rw [input_eq (m := m) (P := P) (N := k+1) len] at h
    exact h

/-- Both finite controls are chosen once, outside all dimensions. -/
theorem controls : ∃ e d, ∀ m P k, 3 ≤ k+1 →
    (device e d m P k).Implements (legal m P (k+1)) (work e d m P k) := by
  obtain ⟨e,c,hb⟩ := FullGraph.budget
  obtain ⟨d,hd⟩ := FullGraph.depth c
  exact ⟨e,d, fun m P _ hn => implements hn hb hd m P⟩

#print axioms live_le
#print axioms implements
#print axioms controls

end CCV.HistoryVerifier.Mixed
