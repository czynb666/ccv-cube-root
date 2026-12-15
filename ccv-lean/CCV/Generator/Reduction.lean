import CCV.Generator.GatesProgram
import CCV.Generator.UnaryTape
import CCV.Generator.Drive

namespace CCV.Generator.Reduction

open CCV.Replay Gates

def height (n : Nat) := sizeBits n - 2
def family (n : Nat) := dag (height n)

theorem bits (n : Nat) : sizeBits n = height n + 2 := by
  have h : 2 ≤ sizeBits n := by
    apply Nat.le_of_not_lt
    intro e
    have h := Nat.lt_log2_self (n := n+2)
    rw [show (n+2).log2 = 0 by unfold sizeBits at e; omega] at h
    omega
  unfold height; omega

theorem size_le (n : Nat) : (family n).size ≤ (n+2)^2 := by
  have a : height n+2 ≤ width (height n) := by
    suffices ∀ k, k+1 ≤ 2^k from this (height n + 1)
    intro k
    induction k with
    | zero => decide
    | succ k ih => rw [Nat.pow_succ]; omega
  have b : width (height n) ≤ n+2 := by
    have e := bits n
    unfold sizeBits at e
    rw [width, show height n+1 = (n+2).log2 by omega]
    exact Nat.log2_self_le (by omega)
  rw [Nat.pow_succ, Nat.pow_one]
  exact Nat.mul_le_mul (Nat.le_trans a b) b

theorem uniform : LogUniform program.compile family 2 2 where
  gates := size_le
  inputs n := Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) (size_le n)
  generate n := by
    have hl : (parameter n).length = height n + 2 := by rw [parameter, length_word, bits]
    have fit : height n + 2 ≤ 2 ^ (height n + 3) := by
      suffices ∀ k, k+2 ≤ 2^(k+3) from this (height n)
      intro k
      induction k with
      | zero => decide
      | succ k ih => rw [Nat.pow_succ 2 (k+3)]; omega
    rw [show 2 * sizeBits n = height n + 1 + (height n + 3) by have := bits n; omega]
    exact Prog.realizes (fun _ hi q => done hl fit hi q)

/-- Each of the low positions in the first `width / 2^s` columns is
    the AND of a contiguous interval, irrespective of the OR half. -/
theorem interval (x : List Bool) {h s j : Nat} (hs : s ≤ h+1)
    (hj : (j+1)*2^s ≤ width h) :
    (dag h).eval x (addr h s j) = true ↔
      ∀ i, j*2^s ≤ i → i < (j+1)*2^s → x[i]?.getD false = true := by
  induction s generalizing j with
  | zero =>
    rw [Nat.pow_zero, Nat.mul_one] at hj
    rw [(dag h).eval_inp x (addr_lt (by omega) hj) (gate_zero hj)]
    simp only [Nat.pow_zero, Nat.mul_one, addr, Nat.zero_mul, Nat.zero_add]
    constructor
    · intro h i l u; rwa [show i = j by omega]
    · intro h; exact h j (Nat.le_refl _) (Nat.lt_succ_self _)
  | succ s ih =>
    have left (v : Nat) : (2*v)*2^s = v*2^(s+1) := by
      rw [Nat.pow_succ, Nat.mul_comm 2 v, Nat.mul_assoc, Nat.mul_comm 2]
    have eq : (2*j+1+1)*2^s = (j+1)*2^(s+1) := by
      rw [show 2*j+1+1 = 2*(j+1) by omega, left]
    have lo : (2*j+1)*2^s ≤ width h := Nat.le_trans
      (Nat.mul_le_mul_right _ (Nat.le_succ _)) (eq.symm ▸ hj)
    have h2 : j < 2^h := by
      have l := Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)) lo
      rw [width_eq] at l
      omega
    have e := gate_succ s false h2
    rw [show lane h false j = j by simp [lane]] at e
    have h3 : j < width h := by rw [width_eq]; omega
    rw [(dag h).eval_bin x (addr_lt (by omega) h3) e]
    change (_ && _) = true ↔ _
    rw [Bool.and_eq_true, ih (by omega) lo, ih (j := 2*j+1) (by omega) (by rw [eq]; exact hj),
      left, eq]
    have l : j*2^(s+1) ≤ (2*j+1)*2^s := by
      rw [← left]; exact Nat.mul_le_mul_right _ (Nat.le_succ _)
    have u : (2*j+1)*2^s ≤ (j+1)*2^(s+1) := by
      rw [← eq]; exact Nat.mul_le_mul_right _ (Nat.le_succ _)
    constructor
    · rintro ⟨a,b⟩ i li ui
      by_cases hm : i < (2*j+1)*2^s
      · exact a i li hm
      · exact b i (by omega) ui
    · intro a
      exact ⟨fun i li ui => a i li (by omega), fun i li ui => a i (by omega) ui⟩

def rootProg := Prog.pre (.act fun _ => ⟨.next, .keep, .keep⟩)
  (.pre (Unary.perSymbol Unary.double) (.ret .inp))

theorem root_run (n s w : Nat) :
    let g := rootProg.compile
    Run g.step g.cost w (g.start (parameter n) none (word w s))
      (g.stop .inp (word w (addr (height n) s 0))) := by
  have h := Unary.exec_shlLength (p := parameter n) (r := (parameter n).tail) (q := none) w s
  have len : (parameter n).tail.length = height n + 1 := by
    rw [List.length_tail, parameter, length_word, bits]; omega
  rw [len, Nat.mul_comm] at h
  exact Done.compile (a := rootProg) (.pre (.act h.start_le h.start_le) (.pre h (.ret h.end_le)))

theorem all_bits (n : Nat) (x : List Bool) :
    let h := height n
    let w := 2*sizeBits n
    let s := Boot.start rootProg.compile program.compile (parameter n) (word w (h+1))
    let b := 8*sizeBits n
    ∃ v t, (v = true ↔ ∀ i, i < width h → x[i]?.getD false = true) ∧
      Run.iter (Boot.next (parameter n) x) s t =
        some (.eval (final program.compile (word w (addr h (h+1) 0)) v)) ∧
      Run.peak (Boot.next (parameter n) x) Boot.live s t ≤ b ∧
      Boot.workspace (parameter n) x s t ≤ 9*b+16 := by
  intro h w s b
  have hit : addr h (h+1) 0 < (family n).size := addr_lt (by omega) (Nat.two_pow_pos _)
  have d : (family n).depth (addr h (h+1) 0) = h+1 := depth_at (by omega) (Nat.two_pow_pos _)
  refine ⟨(family n).eval x (addr h (h+1) 0), ?_⟩
  obtain ⟨t, he, hl, hw⟩ := Boot.evaluate (root_run n (h+1) w) (uniform.implements n) x hit
    (B := b) (by unfold b w; omega)
    (by have := bits n; unfold b h at *; omega)
  refine ⟨t, ?_, he, hl, hw⟩
  simpa [family, h, width] using interval (h := h) (j := 0) x (Nat.le_refl (h+1))
    (by simp [width])

#print axioms uniform
#print axioms interval
#print axioms all_bits

end CCV.Generator.Reduction
