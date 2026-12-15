import CCV.MixedCoefficients.PortSource

namespace CCV.MixedInvRoute
open Sharing MixedClear MixedCoefficients MixedSeries SeriesDag

def maskB (B flag : Nat) (x zero : Port) : Build Port := Ports.selectB B flag x zero
def maskN (B : Nat) := chooseN (B+2) + chooseN (B+2)
def maskD := chooseD

@[simp] theorem mask_size (B flag : Nat) (x zero : Port) (s : Nat) :
    (maskB B flag x zero s).size = maskN B := rfl

theorem maskN_eq (B : Nat) : maskN B = (B+2)*30 := by
  change (B+2)*15 + (B+2)*15 = _
  rw [← Nat.mul_add]

theorem maskN_poly {B : Nat → Nat} (hb : Poly B) : Poly (fun i => maskN (B i)) := by
  have h := (hb.add (Poly.const 2)).selects
  exact h.add h

theorem maskD_bound : maskD ≤ 4 := Nat.le_refl _

/-- Both words use the same fixed patch layout; the flag only affects gate inputs. -/
def maskRoot (B s : Nat) : Port :=
  ⟨fun i => root (s+i*slots 3) 3, fun i => root (s+chooseN (B+2)+i*slots 3) 3⟩

theorem mask_out (B flag : Nat) (x zero : Port) (s : Nat) :
    (maskB B flag x zero s).out = maskRoot B s := rfl

theorem maskRoot_bounds (B s : Nat) {i : Nat} (hi : i < B+2) :
    s ≤ (maskRoot B s).num i ∧ (maskRoot B s).num i < s+chooseN (B+2) ∧
    s+chooseN (B+2) ≤ (maskRoot B s).den i ∧ (maskRoot B s).den i < s+maskN B := by
  simp only [maskRoot, root, maskN, chooseN, show slots 3 = 15 from rfl]
  omega

variable {v : Trace} {ρ : Env} {s d B flag : Nat} {bit : Bool} {x zero : Port} {q : Fraction}

private theorem choose_unsigned {w a b : Nat} {u z : Bus} (hbit : Bit v ρ s d flag (.lit bit))
    (hu : U v ρ s d w u a) (hz : U v ρ s d w z b) :
    Spec v s (chooseB w flag u z) (chooseN w) (fun r =>
      U v ρ (s+chooseN w) (d+chooseD) w r (if bit then a else b)) := by
  obtain ⟨f,hf,rfl⟩ := hu
  obtain ⟨g,hg,rfl⟩ := hz
  exact (chooseB_spec hbit hf hg).map fun _ hr =>
    ⟨_,hr,Words.Wire.choose_val ρ (.lit bit) f g w⟩

/-- The second block reads the original unsigned denominators, at the original depth. -/
theorem select_entry_spec {y : Port} {r : Fraction} (hbit : Bit v ρ s d flag (.lit bit))
    (hx : Entry v ρ s d B x q) (hy : Entry v ρ s d B y r) :
    Spec v s (Ports.selectB B flag x y) (maskN B) (fun o =>
      Entry v ρ (s+maskN B) (d+maskD) B o (if bit then q else r)) := by
  rw [Ports.selectB, Ports.pairB, maskN, ← Nat.add_assoc s]
  have hs := Nat.le_add_right s (chooseN (B+2))
  refine Spec.seq (alu.choose hbit hx.num hy.num) ?_
  intro u hu
  refine Spec.seq (m := 0) (choose_unsigned (hbit.mono hs (Nat.le_refl d))
    (hx.den.mono hs (Nat.le_refl d)) (hy.den.mono hs (Nat.le_refl d))) ?_
  intro z hz
  have hn := hu.mono (Nat.le_add_right _ (chooseN (B+2))) (Nat.le_refl _)
  cases bit
  · exact Spec.pure ⟨hn,hz,hy.pos⟩
  · exact Spec.pure ⟨hn,hz,hx.pos⟩

theorem mask_spec (hbit : Bit v ρ s d flag (.lit bit)) (hx : Entry v ρ s d B x q)
    (hz : Entry v ρ s d B zero fzero) :
    Spec v s (maskB B flag x zero) (maskN B) (fun o =>
      Entry v ρ (s+maskN B) (d+maskD) B o (if bit then q else fzero)) :=
  select_entry_spec hbit hx hz

#print axioms mask_size
#print axioms maskN_eq
#print axioms maskN_poly
#print axioms maskD_bound
#print axioms mask_out
#print axioms maskRoot_bounds
#print axioms select_entry_spec
#print axioms mask_spec

end CCV.MixedInvRoute
