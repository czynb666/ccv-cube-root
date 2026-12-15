import CCV.Spin.Resolvent
import CCV.Ball.Stage

namespace CCV.Spin

open CCV.Ball CCV.Model

variable {n m : Nat} {V : Type} [Space V] (R : Rep n V) {A Y : Mat n}

namespace Mixed

open CCV.Lift.Mixed

theorem tol : (ops R).tol = scalar (1/8) := by
  change inv (scalar (n := n) 8) = scalar (1/8)
  rw [inv_scalar, Rat.div_def, Rat.one_mul]

theorem band (h : Near (1/8) (R.op Y) (R.op A)) : Band (ops R) Y A := by
  rw [Band, tol R]
  change R.LE Y (add A (scalar (1/8))) ∧ R.LE A (add Y (scalar (1/8)))
  constructor <;> intro v <;> rw [R.q_add, R.q_scalar] <;> have := h v <;> grind

theorem close (hn : 2 ≤ n) (u : Val n) (h : Near (1/8) (R.op Y) (R.op ((ops R).proj u))) :
    Close (ops R) u Y := by
  have hb := band R h
  cases u with
  | bit => exact hb
  | plane s =>
    rw [Band, tol R] at hb
    intro i
    have p {X Z : Mat n} (he : R.LE X (add Z (scalar (1/8)))) :
        R.LE (scalar (ellP i X)) (add (scalar (ellP i Z)) (scalar (1/8))) ∧
        R.LE (scalar (ellQ i X)) (add (scalar (ellQ i Z)) (scalar (1/8))) := by
      have ep := ellP_mono R hn i he
      have eq := ellQ_mono R hn i he
      rw [ellP_add, ellP_scalar] at ep
      rw [ellQ_add, ellQ_scalar] at eq
      rw [add_scalar, add_scalar, scalar_le R, scalar_le R]; exact ⟨ep,eq⟩
    rw [Band, Band, tol R]
    exact ⟨⟨(p hb.1).1, (p hb.2).1⟩, (p hb.1).2, (p hb.2).2⟩

theorem signal (hn : 2 ≤ n) {r : Rat} (hr : 0 < r) {u : Val n} {c : Ticket n (Mat n)}
    (hc : Cert (ops R) (scalar r) u A c)
    (peak : ∀ z ∈ (ops R).slots c, (2 : Rat)^18 * z.a < r)
    (hy : R.PD Y) (h : Near (1/32) (R.op Y) (R.op A)) : Close (ops R) u ((ops R).bounded Y) := by
  have ha := (pd_iff R hn).mp hc.pd
  have hs : jordan ((ops R).proj u) ((ops R).proj u) = (ops R).proj u :=
    (compress_I _).symm.trans (proj_pos R hn u)
  obtain ⟨hp,hq⟩ := margin R hn hr hc peak
  have he := exact_signal R ha hs hp hq
  have ht := bounded_near R (by decide +kernel) hy ha h
  exact close R hn u ((ht.trans he).mono (by decide +kernel))

end Mixed

open CCV.Lift

variable {x : Nat → Bool} {gs : List (Gate n)} {s : Store (Val n)}

def exactRows (hn : 3 ≤ n) (m : Nat) (x : Nat → Bool) (gs : List (Gate n)) : Nat → Option (Mat n) :=
  read (Lift.Mixed.alg (model hn) (scalar (radius m))) (Lift.Mixed.net x gs).rows

def Accurate (hn : 3 ≤ n) (A Y : Mat n) : Prop :=
  let T := concrete (by omega : 2 ≤ n)
  T.PD Y ∧ Near (1/32) (T.op Y) (T.op A)

/-- Only actual port rows need to have accurate observations. The decoder
    receives the static kind and the observed row, never the certificate. -/
theorem robust_readout (hn : 3 ≤ n) (hm : 0 < m) (h : run x gs = some s)
    (cap : gs.countP Lift.Mixed.fee ≤ m^3) (obs : Nat → Option (Mat n))
    (accuracy : ∀ p i A, (Lift.Mixed.net x gs).ports.out p = some i →
      exactRows hn m x gs i = some A → (model hn).PD A → ∃ Y, obs i = some Y ∧ Accurate hn A Y) :
    Lift.Mixed.observe (model hn) x gs obs = s.out := by
  have hr := radius_ge_one hm
  have l := concrete_laws hn hr
  funext p
  rw [Lift.Mixed.observe, Lift.Mixed.static_kinds h]
  cases hp : s.out p with
  | none => rfl
  | some u =>
    obtain ⟨i,A,c,hi,_,hv,hc,hb⟩ := certified_ports hn hm h cap p u hp
    obtain ⟨Y,hy,hd,he⟩ := accuracy p i A hi hv hc.pd
    have close : Lift.Mixed.Close (model hn) u ((model hn).bounded Y) :=
      Spin.Mixed.signal (concrete (by omega : 2 ≤ n)) (by omega)
        (by grind : 0 < radius m) hc hb hd he
    have eq := Lift.Mixed.decode_correct l.toOrderLaws (concrete_angles hn) (by omega) close
    simp [hi, hy, eq]

theorem exact_readout (hn : 3 ≤ n) (hm : 0 < m) (h : run x gs = some s)
    (cap : gs.countP Lift.Mixed.fee ≤ m^3) :
    Lift.Mixed.observe (model hn) x gs (exactRows hn m x gs) = s.out := by
  apply robust_readout hn hm h cap
  intro _ _ A _ ha hp
  refine ⟨A, ha, (Spin.Mixed.pd_iff (concrete (by omega : 2 ≤ n)) (by omega)).mp hp, ?_⟩
  intro v; have := N_nonneg v; grind

#print axioms Mixed.signal
#print axioms robust_readout
#print axioms exact_readout

end CCV.Spin
