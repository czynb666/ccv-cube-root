import CCV.Spin.Compare
import CCV.Spin.Cone
import CCV.Four.Interface

namespace CCV.Spin.Mixed

open CCV.Ball CCV.Model CCV.Lift.Mixed

variable {n : Nat} {V : Type} [Space V] (R : Rep n V)
    {A : Mat n} {u : Four.Wire n} {c : Ticket n (Mat n)}

def bit (b : Bool) (x : Rat) : Ticket n (Mat n) :=
  ⟨.bit b, if b then scalar x else scalar 0, if b then scalar 0 else scalar x⟩

def plane (u : Four.Wire n) : Ticket n (Mat n) := ⟨.plane u.tag, Cone.wireC u, Cone.wireD u⟩

def ticket : Four.Cert n → Ticket n (Mat n)
  | .bit b x => bit b x
  | .plane w => plane w

theorem scalar_map : Four.ScalarMap (ops R) scalar where
  num _ := rfl
  add := add_scalar
  mul := scl_scalar
  mono h := by
    intro u
    rw [R.q_scalar, R.q_scalar]
    exact Rat.mul_le_mul_of_nonneg_right h (N_nonneg _)
  nonzero h e := Rat.ne_of_gt h (scalar_inj e)

theorem plane_proj (s : Plane n) : (ops R).proj (.plane s) = Cone.proj s := by cases s <;> rfl

theorem ops_Q : (ops R).Q = Q := funext compl_P

theorem compl_zero : sub (n := n) (scalar 1) (scalar 0) = scalar 1 := by
  rw [sub_scalar]; congr 1; grind

theorem compl_one : sub (n := n) (scalar 1) (scalar 1) = scalar 0 := by
  rw [sub_scalar, Rat.sub_self]

theorem empty_eq (hn : 2 ≤ n) (h : R.Supported (scalar 0) A) : A = scalar 0 := by
  apply R.op_injective hn; funext u
  have e := (h.image (R.op A u)).mpr ⟨u, rfl⟩
  rw [← e, R.op_scalar, R.op_scalar]
  apply R.ext; intro t; simp only [ip_smul_right, Rat.zero_mul]

theorem cone_iff (hn : 2 ≤ n) (E : Fin n → Mat n) : (ops R).cone E A ↔
    ∃ w, Four.Full w ∧ A = scl (Four.sigma n)⁻¹ (weighted E w) := by
  have idn (w : Z n) : (ops R).scale ((ops R).inv (ops R).sigma)
      ((List.finRange n).foldl (fun s i => (ops R).add s ((ops R).scale (scalar (w i)) (E i)))
        ((ops R).num 0)) = scl (Four.sigma n)⁻¹ (weighted E w) := by
    rw [sigma_eq R hn]
    change scl (inv (scalar (n := n) (Four.sigma n))).a (weighted E w) = _
    rw [inv_scalar]; rfl
  constructor
  · rintro ⟨v, hv, ⟨i,j,hij,hi,hj⟩, rfl⟩
    let w : Z n := fun k => (v k).a
    have pos (k : Fin n) (h : (ops R).positive (v k)) : 0 < w k ∧ v k = scalar (w k) := by
      obtain ⟨t, ht, he⟩ := (positive_iff R).mp h
      unfold w; rw [he]; exact ⟨ht, rfl⟩
    have aux (k : Fin n) : 0 ≤ w k ∧ v k = scalar (w k) := by
      rcases hv k with he | h
      · unfold w; rw [he]; exact ⟨Rat.le_refl, rfl⟩
      · exact ⟨Rat.le_of_lt (pos k h).1, (pos k h).2⟩
    refine ⟨w, (Four.full_iff w).mpr ⟨fun k => (aux k).1, i, j, hij, (pos i hi).1, (pos j hj).1⟩, ?_⟩
    rw [← idn w, show v = fun k => scalar (w k) from funext fun k => (aux k).2]
  · rintro ⟨w, hw, rfl⟩
    rw [← idn w]; exact (scalar_map R).cone hw E

theorem wire_cases (h : u.Valid) :
    (∃ w, Four.Full w ∧ u = ⟨.empty, .full w⟩) ∨
    (∃ i x y, 0 < x ∧ 0 < y ∧ u = ⟨.atom i x, .atom i y⟩) ∨
    (∃ w, Four.Full w ∧ u = ⟨.full w, .empty⟩) := by
  rcases u with ⟨p,q⟩
  obtain ⟨hp,hq,h⟩ := h
  cases p <;> cases q <;> simp only [Four.Dir.tag, Plane.dual, Plane.atom.injEq] at h
  all_goals try contradiction
  · exact .inl ⟨_, hq, rfl⟩
  · subst_vars; exact .inr (.inl ⟨_, _, _, hp, hq, rfl⟩)
  · exact .inr (.inr ⟨_, hp, rfl⟩)

theorem support_C (hn : 2 ≤ n) {w : Z n} (hw : Four.Full w) : R.Supported (scalar 1) (C w) :=
  (R.support_full hn).mpr (R.pd_of_pos (C_a_pos hn hw) (det_C_pos hn hw))

theorem support_D (hn : 2 ≤ n) {w : Z n} (hw : Four.Full w) : R.Supported (scalar 1) (D w) :=
  (R.support_full hn).mpr (R.pd_of_pos (D_a_pos hn hw) (det_D_pos hn hw))

theorem plane_support (hn : 2 ≤ n) (hu : u.Valid) : Four.Support (ops R) (plane u) := by
  rcases wire_cases hu with ⟨w,hw,rfl⟩ | ⟨i,x,y,hx,hy,rfl⟩ | ⟨w,hw,rfl⟩
  · refine ⟨R.support_zero, ?_, (cone_iff R hn P).mpr ⟨w, hw, rfl⟩⟩
    change R.Supported (sub (scalar 1) (scalar 0)) (D w)
    rw [compl_zero]; exact support_D R hn hw
  · refine ⟨R.support_projector (P_sq hn i) hx, ?_, ?_⟩
    · change R.Supported (sub (scalar 1) (P i)) (scl y (Q i))
      rw [compl_P]; exact R.support_projector (Q_sq hn i) hy
    · refine ⟨_, _, pos_scalar R hx, pos_scalar R hy, rfl, ?_⟩
      rw [ops_Q]; rfl
  · refine ⟨support_C R hn hw, ?_, ?_⟩
    · change R.Supported (sub (scalar 1) (scalar 1)) (scalar (n := n) 0)
      rw [compl_one]; exact R.support_zero
    · change (ops R).cone (ops R).Q (C w)
      rw [ops_Q]; exact (cone_iff R hn Q).mpr ⟨w, hw, rfl⟩

theorem bit_support (hn : 2 ≤ n) (b : Bool) {x : Rat} (hx : 0 < x) :
    Four.Support (ops R) (bit b x) := by
  have hs := (R.support_full hn).mpr (R.scalar_pd hx)
  cases b
  · refine ⟨R.support_zero, ?_, pos_scalar R hx⟩
    change R.Supported (sub (scalar 1) (scalar 0)) (scalar x)
    rw [compl_zero]; exact hs
  · refine ⟨hs, ?_, pos_scalar R hx⟩
    change R.Supported (sub (scalar 1) (scalar 1)) (scalar 0)
    rw [compl_one]; exact R.support_zero

theorem support (hn : 2 ≤ n) {v : Four.Cert n} (h : v.Valid) : Four.Support (ops R) (ticket v) := by
  cases v with
  | bit b x => exact bit_support R hn b h
  | plane => exact plane_support R hn h

theorem delta_eq (hn : 2 ≤ n) (A : Mat n) : (ops R).delta A = scalar (Four.sigma n * det A) := by
  rw [Ops.delta, sigma_eq R hn]; exact scl_scalar ..

theorem slots_plane (hn : 2 ≤ n) (hu : u.Valid) : (ops R).slots (plane u) = u.losses.map scalar := by
  rcases wire_cases hu with ⟨w,hw,rfl⟩ | ⟨i,x,y,hx,hy,rfl⟩ | ⟨w,hw,rfl⟩
  · change (ops R).fullSlots (ops R).ellQ (D w) = (Four.slots w).map scalar
    exact (scalar_map R).full_slots hw (fun _ _ => rfl) (fun x _ => inv_scalar x)
      (fun i => congrArg scalar (ellQ_D hn w i)) (by rw [delta_eq R hn, sigma_det_D hn])
  · change [scalar (n := n) (ellP i (scl x (P i))), scalar (ellQ i (scl y (Q i)))] =
      [scalar x, scalar y]
    rw [ellP_scl, ellQ_scl, ellP_P hn, ellQ_Q hn, Rat.mul_one, Rat.mul_one]
  · change (ops R).fullSlots (ops R).ellP (C w) = (Four.slots w ++ []).map scalar
    rw [List.append_nil]
    exact (scalar_map R).full_slots hw (fun _ _ => rfl) (fun x _ => inv_scalar x)
      (fun i => congrArg scalar (ellP_C hn w i)) (by rw [delta_eq R hn, sigma_det_C hn])

theorem slots (hn : 2 ≤ n) {v : Four.Cert n} (h : v.Valid) :
    (ops R).slots (ticket v) = v.losses.map scalar := by
  cases v with
  | bit b _ => cases b <;> rfl
  | plane => exact slots_plane R hn h

#print axioms scalar_map
#print axioms cone_iff
#print axioms support
#print axioms slots

end CCV.Spin.Mixed
