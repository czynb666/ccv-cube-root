import CCV.Mantissa.ThetaDefs

namespace CCV.Mantissa
open Words Words.Bits Sharing Replay

variable {w A D : Nat}

theorem theta_fits (B : Nat) (ha : A < 2^w) (hd : D < 2^w) :
    A * 2^B < 2^thetaWidth w B ∧ A + D < 2^thetaWidth w B := by
  unfold thetaWidth
  constructor
  · apply Nat.lt_trans _ (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self (w+B)))
    rw [Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right ha (Nat.two_pow_pos _)
  · apply Nat.lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide) (show w+1 ≤ w+B+1 by omega))
    rw [Nat.pow_succ]
    omega

/-- Both intermediate words are exact in the common division width. -/
theorem theta_operands (ρ : Env) (w B : Nat) (x y : Word) :
    let W := thetaWidth w B
    let a := Wire.low w x
    let c := Wire.low w y
    val ρ W (Wire.push B a) = val ρ w x * 2^B ∧
    val ρ W (add (rounds W) a c) = val ρ w x + val ρ w y := by
  dsimp only
  have hw : w ≤ thetaWidth w B := by unfold thetaWidth; omega
  have hp : thetaWidth w B ≤ 2^rounds (thetaWidth w B) := Nat.le_of_lt Nat.lt_log2_self
  obtain ⟨hn,hd⟩ := theta_fits B (val_lt ρ w x) (val_lt ρ w y)
  constructor
  · rw [Wire.push_val, Wire.low_val, Nat.min_eq_left hw, Nat.mul_comm, Nat.mod_eq_of_lt hn]
  · rw [val_add ρ hp, Wire.low_val, Wire.low_val, Nat.min_eq_left hw, Nat.mod_eq_of_lt hd]

theorem thetaWord_val (ρ : Env) (B : Nat) (x : Word) {y : Word} (hD : 0 < val ρ w y) :
    val ρ B (thetaWord w B x y) = thetaQ B (val ρ w x) (val ρ w y) := by
  obtain ⟨hn, hd⟩ := theta_operands ρ w B x y
  have hw : B ≤ thetaWidth w B := by unfold thetaWidth; omega
  rw [Wire.narrow ρ _ hw, thetaWord, divide_val ρ _ (by rw [hd]; omega), hn, hd]
  exact Nat.mod_eq_of_lt (thetaQ_lt B _ hD)

private theorem thetaResult {G : Dag} {xs : List Bool} {p : Build Bus} {n B d q : Nat} {z : Word}
    (h : Spec (dagTrace (compile G p) xs) G.size p n
      (fun a => Sharing.Rep (dagTrace (compile G p) xs) (G.eval xs) (G.size+n) d B a z))
    (he : val (G.eval xs) B z = q) : DivResult G xs p n B d q := by
  obtain ⟨hn, hs, hg, hr⟩ := compile_spec (d := G) (p := p) (x := xs) h
  refine ⟨hn, hs, hg, ?_, hr.busValue_eq.trans he⟩
  exact fun i hi => ⟨Nat.lt_of_lt_of_le (hr i hi).lt (Nat.le_of_eq hn.symm), (hr i hi).depth⟩

theorem compile_thetaB {G : Dag} {xs : List Bool} {d : Nat} {ax ay : Bus}
    (B : Nat) (hx : DivBus G w d ax) (hy : DivBus G w d ay)
    (hD : 0 < busValue G xs w ay) :
    DivResult G xs (thetaB w B ax ay) (thetaN w B) B (d + thetaD w B)
      (thetaQ B (busValue G xs w ax) (busValue G xs w ay)) := by
  let r := thetaB w B ax ay G.size
  apply thetaResult (thetaB_spec B ((hx.rep xs).extend r) ((hy.rep xs).extend r))
  exact thetaWord_val (G.eval xs) B (fun i => .var (ax i)) (y := fun i => .var (ay i)) hD

#print axioms theta_fits
#print axioms theta_operands
#print axioms thetaWord_val
#print axioms compile_thetaB

end CCV.Mantissa
