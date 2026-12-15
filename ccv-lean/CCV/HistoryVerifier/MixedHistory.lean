import CCV.HistoryVerifier.Scaling
import CCV.HistoryVerifier.Mixed

namespace CCV.HistoryVerifier.Mixed
open Replay
open MixedRoots (scale)

variable {M : Machine} {g : Gen} {x : List Bool} {m P N T k p U h e d c a : Nat}

def simulation (e d : Nat) (M : Machine) (g : Gen) (x : List Bool) (k p U m P a : Nat) :=
  task M g x k p U (device e d m P a)

/-- The generator protocol does not depend on any implementation
    constants of the port interpreter. -/
def supply (M : Machine) (g : Gen) (x : List Bool) (k p U m P a : Nat) :=
  (simulation 0 0 M g x k p U m P a).Promise (legal m P (a+1))

private theorem same_format (A B : Device) (hl : A.L = B.L) (hn : A.n = B.n) (sem : Semantics) :
    (task M g x k p U A).Promise sem ↔ (task M g x k p U B).Promise sem := by
  cases A; cases B
  simp only at hl hn
  subst_vars; rfl

theorem independent :
    (simulation e d M g x k p U m P a).Promise (legal m P (a+1)) ↔ supply M g x k p U m P a :=
  same_format (device e d m P a) (device 0 0 m P a) rfl rfl _

private theorem fields_log (m P N : Nat) :
    sizeBits (Encoding.Extra.Mixed.size m P N) ≤ 7 + sizeBits m + 2*sizeBits P + sizeBits N := by
  let b := 15 + m + 2*P + N
  have hw : Encoding.Extra.Mixed.size m P N ≤ sizeBits b :=
    (Nat.log2_lt (show b ≠ 0 by unfold b; omega)).mpr
      (Nat.lt_trans (Nat.lt_add_of_pos_right (by decide : 0 < 2)) Nat.lt_log2_self)
  have h₁ := log_add 15 m
  have h₂ := log_add (15 + m) (2*P)
  have h₃ := log_add (15 + m + 2*P) N
  have h₄ := log_twice P
  have h₅ : sizeBits 15 = 5 := by decide
  have h₆ := log_le (Encoding.Extra.Mixed.size m P N)
  unfold b at hw; omega

def logFactor (c N : Nat) := 5*(sizeBits c+3) + (7 + sizeBits N + sizeBits (N+5))

theorem canonical_length (hp : P ≤ c*(T+1)) (hm : m ≤ c*(T+1)) (N : Nat) :
    sizeBits (scale m P N) ≤ logFactor c N * sizeBits T := by
  have hp' := log_linear hp
  have hm' := log_linear hm
  have hh := Nat.le_mul_of_pos_right (7 + sizeBits N + sizeBits (N+5))
    (show 0 < sizeBits T from Nat.succ_pos _)
  rw [scale]
  apply log_max <;> rw [logFactor, Nat.add_mul, Nat.mul_assoc 5]
  · have := log_add P N; omega
  · let s := Encoding.Extra.Mixed.size m P N
    have h₁ := log_add m (s*((N+5)*P))
    have h₂ := log_mul s ((N+5)*P)
    have h₃ := log_mul (N+5) P
    have h₄ : sizeBits s ≤ _ := fields_log m P N
    change sizeBits (m+s*((N+5)*P)) ≤ _
    omega

theorem shape (hl : sizeBits (scale m P (a+1)) ≤ h * sizeBits (x.length^k)) :
    (simulation e d M g x k p U m P a).Shape (17*h) := by
  let L := scale m P (a+1)
  have h₁ : sizeBits (MixedInput.inputs m P (a+1)) ≤ sizeBits L := log_mono (Nat.le_max_right ..)
  have h₂ := FullGraph.Packet.short m P a
  have h₃ : sizeBits P ≤ sizeBits L := log_mono (Nat.le_trans (Nat.le_add_right ..) (Nat.le_max_left ..))
  have h₄ : sizeBits (a+1) ≤ sizeBits L := log_mono (Nat.le_trans (Nat.le_add_left ..) (Nat.le_max_left ..))
  have h₅ := log_mul P (a+1+3)
  have h₆ := log_add (a+1) 3
  have h₇ : sizeBits 3 = 3 := by decide
  have h₈ : 0 < sizeBits L := Nat.succ_pos _
  change sizeBits (MixedInput.inputs m P (a+1)) + 2*sizeBits (P*(a+1+3)) +
    (parameter (FullGraph.Packet.pack m P a)).length ≤ 17*h*sizeBits (x.length^k)
  rw [parameter, length_word, Nat.mul_assoc]
  unfold L at *; omega

def coefficient (M : Machine) (g : Gen) (e d c h : Nat) :=
  Instance.factor M g (17*h) (multiplier (factor e d) c h 4)

theorem history (hi : (device e d m P a).Implements (legal m P (a+1)) (work e d m P a))
    (hk : 1 ≤ k) (hp : P ≤ c*(x.length^k+1))
    (hl : sizeBits (scale m P (a+1)) ≤ h * sizeBits (x.length^k))
    (ok : supply M g x k p U m P a) (t : Fin (x.length^k+1)) (q : Bit M (x.length^k)) :
    let E := simulation e d M g x k p U m P a
    E.solve hi t q = some (truth x t q) ∧
      E.Measured t q (coefficient M g e d c h * order (x.length^k) p U 4) :=
  Instance.history_of_device (e := simulation e d M g x k p U m P a) hi (clock_ge hk x.length)
    (shape hl) (by decide : 1 ≤ 4) (scale_work hp hl (factor e d) 4) (independent.mpr ok) t q

/-- A fixed alphabet of `a+1` atoms. The two exponents determine fixed
    address and gate programs. Neither is a parameter to the supplier. -/
theorem canonical (M : Machine) (g : Gen) (c a : Nat) (hn : 3 ≤ a+1) :
    ∃ (e d K : Nat) (hi : ∀ m P, (device e d m P a).Implements (legal m P (a+1)) (work e d m P a)),
    ∀ (x : List Bool) (k p U m P : Nat), 1 ≤ k → P ≤ c*(x.length^k+1) → m ≤ c*(x.length^k+1) →
      supply M g x k p U m P a → ∀ (t : Fin (x.length^k+1)) (q : Bit M (x.length^k)),
        let E := simulation e d M g x k p U m P a
        E.solve (hi m P) t q = some (truth x t q) ∧ E.Measured t q (K * order (x.length^k) p U 4) := by
  obtain ⟨e, d, h⟩ := controls
  refine ⟨e, d, coefficient M g e d c (logFactor c (a+1)), fun m P => h m P a hn, ?_⟩
  intro x k p U m P hk hp hm ok t q
  exact history (h m P a hn) hk hp (canonical_length hp hm (a+1)) ok t q

#print axioms independent
#print axioms history
#print axioms canonical

end CCV.HistoryVerifier.Mixed
