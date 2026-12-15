import CCV.RowLayout.Power
import CCV.RowLayout.Network
import CCV.Sharing.Tree

namespace CCV.RowLayout
open Sharing Words Model

/-- A smaller alternative to the rectangular prefix when only the
    terminal alias relation is needed. It builds the initial matrix too. -/
def seedH (w n m : Nat) := 3 * Encoding.height w n m + 7
def seedN (w n m : Nat) := 2*n * (2*n * slots (seedH w n m))
def seedWord (w n m p : Nat) : Word := fun q =>
  Encoding.Circuit.clip (inputs w n m) (seed w n m p q)

def seedB (w n m : Nat) (src : Bus) : Build Grid :=
  parB (2*n) (2*n * slots (seedH w n m)) fun p =>
    patches (2*n) (seedH w n m) (seedWord w n m p) src

def linksB (w n m : Nat) (src : Bus) : Build Grid :=
  seqB (seedB w n m src) (powerB (2*n) (Encoding.height w n m) (Encoding.height w n m))

def linksN (w n m : Nat) :=
  seedN w n m + powerN (2*n) (Encoding.height w n m) (Encoding.height w n m)
def linksD (w n m : Nat) :=
  seedH w n m + 1 + powerD (Encoding.height w n m) (Encoding.height w n m)

variable {w n m p q b d : Nat} {v : Trace} {ρ x : Env} {src : Bus} {gs : List BGate}

theorem seed_spec (a : Raw w n m ρ x gs) (hx : Rep v ρ b d (inputs w n m) src Expr.var) :
    Spec v b (seedB w n m src) (seedN w n m) (fun u =>
      Links v ρ (b+seedN w n m) (d+seedH w n m+1) (2*n) u (hop gs)) := by
  have hdepth (i : Nat) : Shallow (2*n) (seedWord w n m i) (seedH w n m) := by
    intro j _
    rw [seedWord, Encoding.Circuit.clip_depth, seed, seedH]
    refine Nat.le_trans (Encoding.depth_atRow (d := 0) (fun _ => Nat.le_refl 0)) ?_
    omega
  have a' : Raw w n m (truncate (inputs w n m) ρ) x gs :=
    a.replace fun _ hi => ite_eq_left hi
  unfold seedB seedN
  refine (parWords_spec (f := seedWord w n m) (v := v) (ρ := ρ) (w := 2*n)
    (d := d+seedH w n m+1) ?_).map ?_
  · intro i _
    refine patches_spec ?_ (hdepth i)
    intro j _
    exact (clip_refs _ _).models (hx.mono (Nat.le_add_right _ _) (Nat.le_refl d))
  · intro u hu i hi j hj
    have t := hu i hi j hj
    refine ⟨t.lt, t.eval.trans ?_, t.depth⟩
    rw [seedWord, clip_val, Expr.eval]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    exact seed_eval a' i hi j hj

theorem links_size (w n m b : Nat) (src : Bus) :
    (linksB w n m src b).size = linksN w n m := by
  simp only [linksB, seqB, power_size, linksN]; rfl

theorem links_spec (a : Raw w n m ρ x gs) (hx : Rep v ρ b d (inputs w n m) src Expr.var) :
    Spec v b (linksB w n m src) (linksN w n m) (fun u =>
      Links v ρ (b+linksN w n m) (d+linksD w n m) (2*n) u
        (jump (Encoding.height w n m) (hop gs))) := by
  rw [linksB, linksN, linksD, ← Nat.add_assoc b, ← Nat.add_assoc d, ← Nat.add_assoc d]
  refine Spec.seq (seed_spec a hx) ?_
  intro u hu
  have hh := Encoding.height_spec w n m
  exact power_spec (by omega) (hop_closed a) hu _

/-- Agreement between the compact and rectangular realizations, pointwise
    on the entire pointer matrix, including the self-loops of empty slots. -/
theorem links_match (a : Raw w n m ρ x gs) (hx : Rep v ρ b d (inputs w n m) src Expr.var)
    (cap : Nat) :
    Spec v b (linksB w n m src) (linksN w n m) (fun u =>
      ∀ i, i < 2*n → ∀ j, j < 2*n → Bit v ρ (b+linksN w n m) (d+linksD w n m) (u i j)
        (.lit ((prev w n m (Encoding.height w n m) i j).eval
          (stage w n m cap ρ (Encoding.height w n m+1))))) := by
  apply (links_spec a hx).map
  intro u hu i hi j hj
  have ht := jump_stage a cap (Nat.le_refl _) i hi j hj
  have t := hu i hi j hj
  refine ⟨t.lt, t.eval.trans ?_, t.depth⟩
  apply Bool.eq_iff_iff.mpr
  rw [Expr.eval, Expr.eval, decide_eq_true_eq]
  exact ht.symm

#print axioms seed_spec
#print axioms links_size
#print axioms links_spec
#print axioms links_match

end CCV.RowLayout
