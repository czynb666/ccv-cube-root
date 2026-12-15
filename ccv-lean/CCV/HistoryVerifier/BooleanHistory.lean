import CCV.HistoryVerifier.Scaling
import CCV.HistoryVerifier.Boolean

namespace CCV.HistoryVerifier.Boolean
open Replay RowLayout

variable {M : Machine} {g : Gen} {x : List Bool} {w n m c k p U h : Nat}

def simulation (M : Machine) (g : Gen) (x : List Bool) (k p U w n m : Nat) :=
  task M g x k p U (device w n m)

theorem shape (hl : sizeBits (inputs w n m) ≤ h * sizeBits (x.length^k)) :
    (simulation M g x k p U w n m).Shape (9*h) := by
  have hn : n ≤ inputs w n m := Nat.le_trans
    (Nat.le_mul_of_pos_right n (by unfold Encoding.stride; omega : 0 < Encoding.stride w))
    (Nat.le_add_right ..)
  have h₁ := log_mono hn
  have h₂ := LayerCursor.Packed.bits w n m n
  change sizeBits (inputs w n m) + 2*sizeBits n + (parameter (LayerCursor.Packed.encode w n m n)).length
    ≤ 9*h*sizeBits (x.length^k)
  rw [parameter, length_word, Nat.mul_assoc]; omega

def coefficient (M : Machine) (g : Gen) (c h : Nat) :=
  Instance.factor M g (9*h) (multiplier factor c h 3)

theorem history (hk : 1 ≤ k) (hn : n ≤ c*(x.length^k+1))
    (hl : sizeBits (inputs w n m) ≤ h * sizeBits (x.length^k))
    (ok : (simulation M g x k p U w n m).Promise (legal w n))
    (t : Fin (x.length^k+1)) (q : Bit M (x.length^k)) :
    let e := simulation M g x k p U w n m
    e.solve (implements w n m) t q = some (truth x t q) ∧
      e.Measured t q (coefficient M g c h * order (x.length^k) p U 3) :=
  Instance.history_of_device (e := simulation M g x k p U w n m) (implements w n m)
    (clock_ge hk x.length) (shape hl) (by decide : 1 ≤ 3) (scale_work hn hl factor 3) ok t q

def fieldWidth (n m : Nat) := sizeBits (2*n+m)

def logFactor (c : Nat) := 8*(sizeBits c+3)+7

theorem canonical_length {T : Nat} (hn : n ≤ c*(T+1)) (hm : m ≤ c*(T+1)) :
    sizeBits (inputs (fieldWidth n m) n m) ≤ logFactor c * sizeBits T := by
  let w := fieldWidth n m
  have h₁ := log_add (n * Encoding.stride w) m
  have h₂ := log_mul n (Encoding.stride w)
  have h₃ := log_le (Encoding.stride w)
  have h₄ : w ≤ 2*sizeBits n + sizeBits m :=
    Nat.le_trans (log_add (2*n) m) (Nat.add_le_add_right (log_twice n) _)
  have h₅ := log_linear hn
  have h₆ := log_linear hm
  have h₇ : 0 < sizeBits T := Nat.succ_pos _
  change sizeBits (n*Encoding.stride w+m) ≤ _
  rw [logFactor, Nat.add_mul, Nat.mul_assoc 8]
  unfold Encoding.stride at *; omega

/-- For the canonical fixed-stride wire format no size hypothesis on the
    bit-level input, evaluator or simulation is required. -/
theorem canonical (M : Machine) (g : Gen) (c : Nat) :
    ∃ K, ∀ (x : List Bool) (k p U n m : Nat), 1 ≤ k → n ≤ c*(x.length^k+1) →
      m ≤ c*(x.length^k+1) →
      let w := fieldWidth n m
      let e := simulation M g x k p U w n m
      e.Promise (legal w n) → ∀ (t : Fin (x.length^k+1)) (q : Bit M (x.length^k)),
        e.solve (implements w n m) t q = some (truth x t q) ∧
        e.Measured t q (K * order (x.length^k) p U 3) := by
  refine ⟨coefficient M g c (logFactor c), ?_⟩
  intro x k p U n m hk hn hm w e ok t q
  exact history hk hn (canonical_length hn hm) (p := p) (U := U) ok t q

#print axioms history
#print axioms canonical

end CCV.HistoryVerifier.Boolean
