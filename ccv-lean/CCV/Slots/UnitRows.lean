import CCV.Slots.Schedule

namespace CCV.Slots.Mix

open CCV.Ball CCV.Spin CCV.Lift CCV.Lift.Mixed CCV.Model

variable {n : Nat}

abbrev unitAlg (hn : 3 ≤ n) := alg (model hn) (scalar 1)

def Small (hn : 3 ≤ n) (A : Mat n) : Prop :=
  Lower (1/4) ((rep hn).op A) ∧ Upper 4 ((rep hn).op A)

def PackOK : Form n → Prop
  | .pack i j => i ≠ j
  | _ => True

variable (hn : 3 ≤ n)

theorem small_one : Small hn (scalar 1) := by
  constructor <;> intro u <;> rw [(rep hn).q_scalar] <;> have := N_nonneg u <;> grind

theorem small_inv {A : Mat n} (h : Small hn A) : Small hn (inv A) := by
  have hp := (rep hn).pd_of_lower (by decide +kernel) h.1
  have hl : (rep hn).LE A (scalar 4) := by intro u; rw [(rep hn).q_scalar]; exact h.2 u
  have h1 := (rep hn).inv_antitone hp ((rep hn).scalar_pd (by decide)) hl
  rw [inv_scalar] at h1
  refine ⟨?_, inverse_upper (by decide) h.1 ((rep hn).inv_pair_of_pd hp).1⟩
  intro u; have hu := h1 u; rw [(rep hn).q_scalar, ← Rat.one_mul (4 : Rat)⁻¹, ← Rat.div_def] at hu
  exact hu

theorem raw_bounds (v : Form n) (hv : PackOK v) :
    Lower (1/4) ((rep hn).op (Spin.Mixed.rawUnit v)) ∧
    Upper 2 ((rep hn).op (Spin.Mixed.rawUnit v)) := by
  have h2 : 2 ≤ n := by omega
  have num (t : Rat) (h1 : 1/4 ≤ t) (h2 : t ≤ 2) :
      Lower (1/4) ((rep hn).op (scalar t)) ∧ Upper 2 ((rep hn).op (scalar t)) := by
    constructor <;> intro u <;> rw [(rep hn).q_scalar]
    · exact Rat.mul_le_mul_of_nonneg_right h1 (N_nonneg u)
    · exact Rat.mul_le_mul_of_nonneg_right h2 (N_nonneg u)
  cases v with
  | neg | splitP => exact num 1 (by decide +kernel) (by decide)
  | meet => exact num (1+1)⁻¹ (by decide +kernel) (by decide +kernel)
  | join => exact num (1+1) (by decide +kernel) (by decide +kernel)
  | dual =>
    exact num (Four.sigma n) (by have := half_lt_sigma h2; grind)
      (Rat.le_trans (Four.sigma_le_one h2) (by decide))
  | splitQ =>
    apply num (Four.sigma n)⁻¹
    · apply Rat.le_of_mul_le_mul_right _ (Four.sigma_pos h2)
      rw [Rat.mul_comm (Four.sigma n)⁻¹, Rat.mul_inv_cancel _ (Rat.ne_of_gt (Four.sigma_pos h2))]
      have := Four.sigma_le_one h2; grind
    · simpa only [Rat.div_def, Rat.one_mul] using Four.inv_sigma_le_two h2
  | pack i j =>
    obtain ⟨hl,hu⟩ := (rep hn).pack_bounds h2 (i := i) (j := j) hv
    refine ⟨hl, ?_⟩
    intro u; exact Rat.le_trans (hu u) (Rat.mul_le_mul_of_nonneg_right (by decide +kernel) (N_nonneg u))

theorem raw_small (v : Form n) (hv : PackOK v) : Small hn (Spin.Mixed.rawUnit v) := by
  obtain ⟨hl,hu⟩ := raw_bounds hn v hv
  refine ⟨hl, ?_⟩
  intro u; exact Rat.le_trans (hu u) (Rat.mul_le_mul_of_nonneg_right (by decide) (N_nonneg u))

theorem raw_plus_small (v : Form n) (hv : PackOK v) :
    Small hn (add (Spin.Mixed.rawUnit v) (scalar 1)) := by
  obtain ⟨hl,hu⟩ := raw_bounds hn v hv
  constructor <;> intro u <;> rw [(rep hn).q_add, (rep hn).q_scalar] <;>
    have := hl u <;> have := hu u <;> have := N_nonneg u <;> grind

/-- Every subexpression at scale one is checked, not just the output port. -/
inductive Checked (hn : 3 ≤ n) : Expr (lang n) → Mat n → Prop where
  | port (p) : Checked hn (.port p) (scalar 1)
  | src (b) (eq : (unitAlg hn).src b = scalar 1) : Checked hn (.src b) (scalar 1)
  | unary {u A Y} (o : Unary n) (ha : Checked hn u A) (ok : ∀ i, legal (.un o i))
      (eq : (unitAlg hn).un o A = Y) (hy : Small hn Y) : Checked hn (.un o u) Y
  | binary {u v A B Y} (o : Binary n) (ha : Checked hn u A) (hb : Checked hn v B)
      (eq : (unitAlg hn).bin o A B = Y) (hy : Small hn Y) : Checked hn (.bin o u v) Y

theorem Checked.low : Checked hn (.src .low) (scalar 1) := .src _ inv_one

theorem Checked.inv_one (p : Nat) : Checked hn (.un .inv (.port p)) (scalar 1) :=
  .unary _ (.port _) (fun _ => trivial) Spin.inv_one (small_one hn)

theorem checked_seed (u : Val n) : Checked hn (seed u) (scalar 1) := by
  apply Checked.binary (.seed u) (.src .high rfl) (Checked.low hn) _ (small_one hn)
  change add (scl 1 ((model hn).proj u)) (scl 1 (sub (scalar 1) ((model hn).proj u))) = _
  rw [scl_one, scl_one, Spin.Mixed.add_compl]

theorem checked_raw (v : Form n) (hv : PackOK v) (p q : Nat) :
    Checked hn (rawExpr v p q) (Spin.Mixed.rawUnit v) := by
  have hu := raw_small hn v hv
  have h2 : 2 ≤ n := by omega
  cases v with
  | neg => exact Checked.inv_one hn p
  | dual =>
    apply Checked.unary (.lin .dual) (Checked.inv_one hn p) (fun _ => trivial) _ hu
    change scl ((ops (rep hn)).sigma).a (hat (scalar 1)) = _
    rw [Spin.Mixed.sigma_eq _ h2, hat_scalar, scl_scalar, Rat.mul_one]; rfl
  | meet =>
    have h := Checked.binary .add (Checked.inv_one hn p) (Checked.inv_one hn q)
      (add_scalar 1 1) (raw_small hn .join trivial)
    exact .unary .inv h (fun _ => trivial) (inv_scalar _) hu
  | join => exact .binary .add (.port p) (.port q) (add_scalar ..) hu
  | pack i j =>
    apply Checked.binary (.pack i j) (.port p) (.port q) _ hu
    change add (scl 1 (P i)) (scl 1 (P j)) = _
    rw [scl_one, scl_one]; rfl
  | splitP i =>
    have h := Checked.unary (.lin (.ellP i)) (Checked.inv_one hn p) (fun _ => trivial)
      (congrArg scalar (ellP_scalar i 1)) (small_one hn)
    exact .unary .inv h (fun _ => trivial) inv_one hu
  | splitQ i =>
    apply Checked.unary (.lin (.scaledQ i)) (.port p) (fun _ => trivial) _ hu
    change scl (inv ((ops (rep hn)).sigma)).a (scalar (ellQ i (scalar 1))) = _
    rw [Spin.Mixed.sigma_eq _ h2, inv_scalar, ellQ_scalar, scl_scalar, Rat.mul_one]; rfl

theorem checked_out (v : Form n) (hv : PackOK v) (p q : Nat) : Checked hn (out v p q) (scalar 1) := by
  have h := Checked.binary .add (checked_raw hn v hv p q) (Checked.low hn) rfl (raw_plus_small hn v hv)
  have hi := Checked.unary .inv h (fun _ => trivial) rfl (small_inv hn (raw_plus_small hn v hv))
  have eq : (unitAlg hn).bin (.addLc v) (inv (add (Spin.Mixed.rawUnit v) (scalar 1)))
      (scalar 1) = scalar 1 := by
    change add _ (scl 1 ((ops (rep hn)).lc v)) = _
    rw [scl_one, Spin.Mixed.lc_eq _ (by omega : 2 ≤ n)]
    exact Spin.Mixed.add_compl _
  exact .unary .inv (.binary (.addLc v) hi (Checked.low hn) eq (small_one hn))
    (fun _ => trivial) inv_one (small_one hn)

def CheckedSide (hn : 3 ≤ n) : Option (Expr (lang n)) → Prop
  | none => True
  | some u => Checked hn u (scalar 1)

theorem checked_emit (x : Nat → Bool) (g : Gate n) {w z} (ok : g.eval x w = some z) :
    CheckedSide hn (emit x g).1 ∧ CheckedSide hn (emit x g).2 := by
  cases g with
  | pad | drop => exact ⟨trivial,trivial⟩
  | input | const | load => exact ⟨checked_seed hn _,trivial⟩
  | copy => exact ⟨Checked.port _,trivial⟩
  | neg p => exact ⟨checked_out hn .neg trivial p p,trivial⟩
  | dual p => exact ⟨checked_out hn .dual trivial p p,trivial⟩
  | cmp p q | meetJoin p q => exact ⟨checked_out hn .meet trivial p q, checked_out hn .join trivial p q⟩
  | pack i j p q =>
    rw [Gate.eval] at ok; split at ok
    · rename_i he; exact ⟨checked_out hn (.pack i j) he p q,trivial⟩
    · contradiction
  | split i p => exact ⟨checked_out hn (.splitP i) trivial p p, checked_out hn (.splitQ i) trivial p p⟩
  | perm f p =>
    rw [Gate.eval] at ok; split at ok
    · rename_i he
      have hp := (atomTable_nodup_iff f).mp he
      exact ⟨Checked.unary (.lin (.perm f)) (.port p) (fun _ => hp)
        (Spin.Mixed.perm_scalar hp 1) (small_one hn),trivial⟩
    · contradiction

#print axioms small_inv
#print axioms raw_bounds
#print axioms checked_raw
#print axioms checked_out
#print axioms checked_emit

end CCV.Slots.Mix
