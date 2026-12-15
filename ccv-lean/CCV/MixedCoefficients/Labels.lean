import CCV.MixedCoefficients.Inverse

namespace CCV.MixedCoefficients
open CCV.MixedSeries CCV.Sharing CCV.Spin CCV.Lift.Mixed CCV.Model

variable {n b : Nat} {X Y : FMat n} {x y : Mat n}

def ftwo := fadd fone fone
def fhalf := fdiv fone ftwo
def fsigma (n : Nat) := fdiv (fnat n) (fmul ftwo (fsub (fnat n) fone))

def fspike (i : Fin n) (a : Fraction) (j : Fin n) := if j = i then a else fzero
def fnormal (i j : Fin n) := fsub (fspike i fone j) (fdiv fone (fnat n))

def mP (i : Fin n) : FMat n := ⟨fhalf, fun j => fmul fhalf (fnormal i j)⟩

def mproj : Val n → FMat n
  | .bit false | .plane .bot => mscalar fzero
  | .bit true | .plane .top => mscalar fone
  | .plane (.atom i) => mP i

def mrawUnit : Form n → FMat n
  | .neg | .splitP _ => mscalar fone
  | .meet => mscalar (finv ftwo)
  | .join => mscalar ftwo
  | .dual => mscalar (fsigma n)
  | .splitQ _ => mscalar (finv (fsigma n))
  | .pack i j => madd (mP i) (mP j)

def mlc (f : Form n) := msub (mscalar fone) (minv (madd (mrawUnit f) (mscalar fone)))

/-- Sum the fibres of the forward table, including repeated images. -/
def mrelabel (f : Fin n → Fin n) (X : FMat n) : FMat n :=
  ⟨X.a, fun j => fsum fun i => fspike (f i) (X.z i) j⟩

def mun (o : Linear n) (X : FMat n) : FMat n :=
  match o with
  | .dual => mscl (fsigma n) (mhat X)
  | .perm f => mrelabel f X
  | .ellP i => mscalar (fadd X.a (fdot (fnormal i) X.z))
  | .scaledQ i => mscl (finv (fsigma n)) (mscalar (fsub X.a (fdot (fnormal i) X.z)))

def mbin (o : Binary n) (X Y : FMat n) : FMat n :=
  match o with
  | .seed t =>
    let S := mproj t
    madd (mscl X.a S) (mscl Y.a (msub (mscalar fone) S))
  | .add => madd X Y
  | .pack i j => madd (mscl X.a (mP i)) (mscl Y.a (mP j))
  | .addLc f => madd X (mscl Y.a (mlc f))

def rawBits (n : Nat) := (n+2) + (n+2) + 1
def lcBits (n : Nat) := invBits n (rawBits n + 1) + 1

/-- A common envelope for the forward sum, the split dot product, the fixed
    correction and the two scaled columns of a seed. -/
def labelBits (n b : Nat) :=
  (b+1)*n + dotBits n (n+1) b + lcBits n + (b+b+rawBits n+1)

theorem labelBits_poly {n b : Nat → Nat} (hn : Poly n) (hb : Poly b) :
    Poly (fun i => labelBits (n i) (b i)) := by
  have h1 := Poly.const 1
  have hp := hn.add (Poly.const 2)
  have hr : Poly (fun i => rawBits (n i)) := (hp.add hp).add h1
  have hl : Poly (fun i => lcBits (n i)) := (invBits_poly hn (hr.add h1)).add h1
  have hd := dotBits_poly hn (hn.add h1) hb
  exact ((((hb.add h1).mul hn).add hd).add hl).add (((hb.add hb).add hr).add h1)

theorem good_two : Good 1 ftwo 2 := by
  rw [show (2 : Rat) = 1 + 1 by decide +kernel]
  exact (Good.one 0).add (Good.one 0)

theorem good_half : Good 1 fhalf (1/2) := (Good.one 0).div good_two

theorem good_sigma (n : Nat) : Good (n + (1 + (n+1))) (fsigma n) (Four.sigma n) :=
  (Good.nat n).div (good_two.mul ((Good.nat n).sub (Good.one 0)))

theorem good_spike {a : Fraction} {r : Rat} (i : Fin n) (ha : Good b a r) (j : Fin n) :
    Good b (fspike i a j) (Four.spike i r j) := by
  unfold fspike Four.spike
  split
  · exact ha
  · exact Good.zero b

theorem good_normal (i j : Fin n) : Good (n+1) (fnormal i j) (normal i j) :=
  ((good_spike i (Good.one 0) j).sub ((Good.one 0).div (Good.nat n))).mono (by omega)

theorem good_P (i : Fin n) : MGood (n+2) (mP i) (P i) :=
  ⟨good_half.mono (by omega), fun j => (good_half.mul (good_normal i j)).mono (by omega)⟩

theorem good_proj (hn : 3 ≤ n) (t : Val n) : MGood (n+2) (mproj t) ((model hn).proj t) := by
  rcases t with (_ | _) | (_ | i | _)
  · exact MGood.scalar (Good.zero _)
  · exact MGood.scalar (Good.one _)
  · exact MGood.scalar (Good.zero _)
  · exact good_P i
  · exact MGood.scalar (Good.one _)

theorem good_rawUnit (f : Form n) : MGood (rawBits n) (mrawUnit f) (Spin.Mixed.rawUnit f) := by
  have ht := (Good.one 0).add (Good.one 0)
  cases f with
  | neg | splitP => exact MGood.scalar (Good.one _)
  | meet => exact MGood.scalar (ht.inv.mono (by unfold rawBits; omega))
  | join => exact MGood.scalar (ht.mono (by unfold rawBits; omega))
  | dual => exact MGood.scalar ((good_sigma n).mono (by unfold rawBits; omega))
  | splitQ => exact MGood.scalar ((good_sigma n).inv.mono (by unfold rawBits; omega))
  | pack i j => exact (good_P i).add (good_P j)

theorem good_lc (hn : 3 ≤ n) (f : Form n) : MGood (lcBits n) (mlc f) ((model hn).lc f) := by
  rw [Spin.model, Spin.Mixed.lc_eq _ (by omega : 2 ≤ n)]
  have h1 := MGood.scalar (n := n) (Good.one 0)
  simpa only [Nat.zero_add, Nat.add_zero, lcBits, mlc, Spin.Mixed.corrector] using
    h1.sub ((good_rawUnit f).add h1).inv

theorem good_relabel (f : Fin n → Fin n) (hx : MGood b X x) :
    MGood (b + (b+1)*n) (mrelabel f X) (Spin.relabel f x) := by
  refine ⟨hx.a.mono (Nat.le_add_right ..), fun j => ?_⟩
  exact (good_sum fun i => good_spike (f i) (hx.z i) j).mono (Nat.le_add_left ..)

theorem good_un (hn : 3 ≤ n) (o : Linear n) (hx : MGood b X x) :
    MGood (labelBits n b) (mun o X) (Slots.Mix.un hn o x x) := by
  have h2 : 2 ≤ n := by omega
  cases o with
  | dual =>
    change MGood _ _ (scl ((ops (Slots.Mix.rep hn)).sigma).a (hat x))
    rw [Spin.Mixed.sigma_eq _ h2]
    exact (hx.hat.scl (good_sigma n)).mono (by unfold labelBits rawBits; omega)
  | perm f => exact (good_relabel f hx).mono (by unfold labelBits; omega)
  | ellP i =>
    exact (MGood.scalar (hx.a.add (good_dot (good_normal i) hx.z))).mono
      (by unfold labelBits; omega)
  | scaledQ i =>
    change MGood _ _ (scl (inv ((ops (Slots.Mix.rep hn)).sigma)).a (scalar (ellQ i x)))
    rw [Spin.Mixed.sigma_eq _ h2, inv_scalar]
    exact ((MGood.scalar (hx.a.sub (good_dot (good_normal i) hx.z))).scl (good_sigma n).inv).mono
      (by unfold labelBits rawBits; omega)

theorem good_bin (hn : 3 ≤ n) (o : Binary n) (hx : MGood b X x) (hy : MGood b Y y) :
    MGood (labelBits n b) (mbin o X Y) (Slots.Mix.bin hn o x y) := by
  cases o with
  | seed t =>
    have hs := good_proj hn t
    have hc := (MGood.scalar (Good.one 0)).sub hs
    exact ((hs.scl hx.a).add (hc.scl hy.a)).mono (by unfold labelBits rawBits; omega)
  | add => exact (hx.add hy).mono (by unfold labelBits; omega)
  | pack i j =>
    exact (((good_P i).scl hx.a).add ((good_P j).scl hy.a)).mono
      (by unfold labelBits rawBits; omega)
  | addLc f =>
    exact (hx.add ((good_lc hn f).scl hy.a)).mono (by unfold labelBits; omega)

#print axioms good_proj
#print axioms good_lc
#print axioms good_relabel
#print axioms good_un
#print axioms good_bin
#print axioms labelBits_poly

end CCV.MixedCoefficients
