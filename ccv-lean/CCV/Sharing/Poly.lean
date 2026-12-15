import CCV.Sharing.Address
import CCV.Sharing.Backend

namespace CCV.Sharing
open Replay

/-- Uniform bounds in the external size parameter, including zero. -/
def Poly (f : Nat → Nat) : Prop := ∃ k, ∀ n, f n ≤ (n+2)^k
def Short (f : Nat → Nat) : Prop := Poly (fun n => 2^(f n))

variable {f g : Nat → Nat}

private theorem below_pow (i : Nat) : i < 2^i := by
  induction i with
  | zero => decide
  | succ i ih => rw [Nat.pow_succ]; omega

theorem Poly.const (c : Nat) : Poly (fun _ => c) :=
  ⟨c, fun n => Nat.le_trans (Nat.le_of_lt (below_pow c)) (Nat.pow_le_pow_left (by omega) _)⟩

theorem Poly.param : Poly (fun n => n) := ⟨1, fun n => by rw [Nat.pow_one]; exact Nat.le_add_right n 2⟩

theorem Poly.of_le (hg : Poly g) (h : ∀ n, f n ≤ g n) : Poly f := by
  obtain ⟨k,hk⟩ := hg
  exact ⟨k, fun n => Nat.le_trans (h n) (hk n)⟩

theorem Poly.sub (hf : Poly f) (g : Nat → Nat) : Poly (fun n => f n - g n) :=
  hf.of_le (fun _ => Nat.sub_le _ _)

theorem Poly.mul (hf : Poly f) (hg : Poly g) : Poly (fun n => f n * g n) := by
  obtain ⟨j,hj⟩ := hf
  obtain ⟨k,hk⟩ := hg
  exact ⟨j+k, fun n => by rw [Nat.pow_add]; exact Nat.mul_le_mul (hj n) (hk n)⟩

theorem Poly.add (hf : Poly f) (hg : Poly g) : Poly (fun n => f n + g n) := by
  obtain ⟨j,hj⟩ := hf
  obtain ⟨k,hk⟩ := hg
  refine ⟨max j k + 1, fun n => ?_⟩
  have a := Nat.le_trans (hj n) (Nat.pow_le_pow_right (by omega) (Nat.le_max_left j k))
  have b := Nat.le_trans (hk n) (Nat.pow_le_pow_right (by omega) (Nat.le_max_right j k))
  rw [Nat.pow_succ]
  exact Nat.le_trans (Nat.add_le_add a b) (by rw [← Nat.mul_two]; exact Nat.mul_le_mul_left _ (by omega))

theorem Poly.fits (hf : Poly f) : ∃ k, ∀ n, f n ≤ 2^(k*sizeBits n) := by
  obtain ⟨k,h⟩ := hf
  exact ⟨k, fun n => Nat.le_trans (h n) (polynomial_fit _ _)⟩

theorem Short.bits (hf : Short f) : ∃ k, ∀ n, f n ≤ k*sizeBits n := by
  obtain ⟨k,h⟩ := Poly.fits hf
  refine ⟨k, fun n => ?_⟩
  apply Nat.le_of_not_lt
  intro bad
  exact Nat.not_lt_of_le (h n) (Nat.pow_lt_pow_right (by decide) bad)

theorem Short.const (c : Nat) : Short (fun _ => c) := Poly.const (2^c)

theorem Short.add (hf : Short f) (hg : Short g) : Short (fun n => f n + g n) := by
  unfold Short
  simp only [Nat.pow_add]
  exact Poly.mul hf hg

theorem Short.poly (hf : Short f) : Poly f :=
  Poly.of_le hf (fun _ => Nat.le_of_lt (below_pow _))

theorem Short.slots (hf : Short f) : Poly (fun n => Sharing.slots (f n)) :=
  Poly.sub (hf.add (Short.const 1)) (fun _ => 1)

theorem Poly.bits (hf : Poly f) : Short (fun n => (f n).log2+1) := by
  apply ((hf.add (Poly.const 1)).mul (Poly.const 2)).of_le
  intro n
  rw [Nat.pow_succ]
  by_cases e : f n = 0
  · rw [e]; decide
  · exact Nat.mul_le_mul_right 2 (Nat.le_succ_of_le (Nat.log2_self_le e))

namespace Layers

variable {a : Nat → Layers} {k : Nat → Nat}

theorem dag_poly (hi : Poly (fun n => (a n).inputs)) (hw : Poly (fun n => (a n).width))
    (hk : Poly k) (hh : Short (fun n => (a n).height)) :
    Poly (fun n => ((a n).dag (k n)).size) :=
  hi.add (hk.mul (hw.mul hh.slots))

/-- The transition table is *not* an argument to `dag`. This states precisely
    which short computations a single uniform table still has to implement. -/
theorem uniform_interface (ok : ∀ n, (a n).Valid (k n))
    (hi : Poly (fun n => (a n).inputs)) (hw : Poly (fun n => (a n).width))
    (hk : Poly k) (hh : Short (fun n => (a n).height)) :
    ∃ e, (∀ n, ((a n).dag (k n)).size ≤ (n+2)^e) ∧
      ∀ g c, LogUniform g (fun n => (a n).dag (k n)) e c ↔
        ∀ n, let z := a n
             let w := e*sizeBits n
             let s := c*sizeBits n
             InputRuns g (parameter n) w s z.inputs ∧
             ∀ t, t < k n → ∀ i, i < z.width → ∀ j, j < slots z.height →
               GateRuns g (parameter n) w s (z.base t i+j)
                 (slot (z.wire z.inputs id) z.height (z.body t i) (z.base t i) j) := by
  obtain ⟨e,he⟩ := dag_poly hi hw hk hh
  refine ⟨e, he, fun g c => ?_⟩
  constructor
  · intro u n
    exact ((a n).realizes_iff (ok n) _ _ _ _).mp (u.generate n)
  · intro r
    refine ⟨he, ?_, fun n => ((a n).realizes_iff (ok n) _ _ _ _).mpr (r n)⟩
    intro n
    exact Nat.le_trans (Nat.le_add_right (a n).inputs (k n*(a n).stride)) (he n)

#print axioms Short.bits
#print axioms dag_poly
#print axioms uniform_interface

end Layers
end CCV.Sharing
