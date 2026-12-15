import CCV.MixedBridge.IntegerTick
import CCV.MixedSchedule.Execute

namespace CCV.MixedBridge
open MixedSchedule Encoding.Extra.Mixed Model

def engine (P : Nat) : (N : Nat) → Tick P N
  | 0 => fun _ _ v => v
  | k+1 => integerTick P k

theorem certified (P N : Nat) : Certified N (engine P N) := by
  cases N with
  | zero => trivial
  | succ k => exact fun hn => integer_correct hn P

/-- A fixed number of iterations on finite signed tapes. The input is not
    accompanied by a certificate, a matrix, or an initial approximation. -/
def runBits (m P N : Nat) (xs : List Bool) := evaluateWith m P N (engine P N) xs

theorem run_eq (m P N : Nat) (xs : List Bool) :
    runBits m P N xs = (parseBits m P N xs).bind fun ds =>
      (run (MixedInput.assignment m xs) (List.ofFn ds)).map Store.out :=
  evaluateWith_eq (certified P N) m xs

theorem run_iff (m P N : Nat) (xs : List Bool) (y : MixedInput.Answer N) :
    runBits m P N xs = some y ↔ ∃ b : Data m P N, ∃ ds s,
      xs = List.ofFn b.bits ∧ Reads b ds ∧ 3 ≤ N ∧ run b.input (List.ofFn ds) = some s ∧
        s.out = y := evaluateWith_iff (certified P N) m xs y

theorem reject_iff (m P N : Nat) (xs : List Bool) :
    runBits m P N xs = none ↔ xs.length ≠ MixedInput.inputs m P N ∨
      (MixedInput.circuit m P N).eval xs (MixedInput.flag m P N) = false :=
  MixedSchedule.reject_iff _ _ _ _ _

theorem frame_exact {P k m j : Nat} (hn : 3 ≤ k+1) {b : Data m P (k+1)}
    (ha : MixedInput.ok b = true) (hj : j ≤ stages P) :
    frame hn (integerTick P k) b j = save P (trajectory hn P (MixedInput.assembled b) j) :=
  frame_eq hn (integer_correct hn P) ha hj

#print axioms certified
#print axioms run_eq
#print axioms run_iff
#print axioms reject_iff
#print axioms frame_exact

end CCV.MixedBridge
