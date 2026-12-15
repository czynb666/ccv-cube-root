import CCV.Spin.Laws

namespace CCV.Spin

open CCV.Ball CCV.Lift CCV.Model

variable {n m : Nat} {V : Type} [Space V] (R : Rep n V)
    {xs ys zs : List (Mat n)}

namespace Mixed

open CCV.Lift.Mixed

theorem product_a (xs : List (Mat n)) :
    ((ops R).product xs).a = Capacity.product (xs.map Mat.a) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (x.a * ·) ih

theorem elem_a (xs : List (Mat n)) (k : Nat) :
    ((ops R).elem k xs).a = Capacity.elem k (xs.map Mat.a) := by
  induction xs generalizing k with
  | nil => cases k <;> rfl
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ k =>
      change ((ops R).elem (k+1) xs).a + x.a * ((ops R).elem k xs).a = _
      rw [ih, ih]; rfl

theorem products_a (h : Products (ops R) xs ys) (len : ys.length = xs.length) :
    Capacity.Products (xs.map Mat.a) (ys.map Mat.a) := by
  refine ⟨by simp [len], ?_, ?_⟩
  · rw [← product_a R, ← product_a R, h.total]; exact Rat.le_refl
  · intro ws sub lo hi
    obtain ⟨us, hu, rfl⟩ := List.sublist_map_iff.mp sub
    simp only [List.length_map] at lo hi ⊢
    rw [← product_a R, ← elem_a R]
    exact (R.le_iff.mp (h.part us hu lo hi)).1

theorem paid_a (h : Paired (ops R) ys zs) (p : ∀ z ∈ zs, (ops R).positive z) :
    Capacity.Paid (ys.map Mat.a) (zs.map Mat.a) := by
  induction h with
  | nil => exact .nil
  | cons _ hi _ ih =>
    exact .cons (R.le_iff.mp (p _ (.head _)).2.1).1 (R.le_iff.mp hi).1
      (ih (fun y hy => p y (.tail _ hy)))

theorem move_a {b : Bool} (h : SlotStep (ops R) b xs zs) :
    Capacity.SlotMove b (xs.map Mat.a) (zs.map Mat.a) := by
  cases h with
  | discard => exact .discard
  | perm e => exact .perm (e.map Mat.a)
  | source small =>
    apply Move.source
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact ⟨(R.le_iff.mp (small y hy).1.2.1).1, (R.le_iff.mp (small y hy).2).1⟩
  | pay op =>
    obtain ⟨ys, lo, hi, len, _, prod, pair, pz⟩ := op
    exact .pay ⟨by rw [List.length_map]; omega, by rw [List.length_map]; exact hi,
      _, products_a R prod len, paid_a R pair pz⟩

private theorem flat_a (zs : List (Mat n)) : zs.flatMap (fun x => [x.a]) = zs.map Mat.a := by
  induction zs with
  | nil => rfl
  | cons x zs ih => rw [List.flatMap_cons, ih]; rfl

theorem peak {k : Nat} (hm : 0 < m) (hkm : k ≤ m^3) :
    Peak (SlotStep (ops R)) k (fun z => (2 : Rat)^18 * z.a < (9/8 : Rat)^(4096*m)) := by
  intro fees live past e hf z hz
  have h := e.expand (U := Capacity.SlotMove) (fun x => [x.a]) (by
    intro b us vs step; rw [flat_a, flat_a]; exact move_a R step)
  rw [flat_a, flat_a] at h
  exact Capacity.rational_peak hm hkm _ _ _ h hf _ (List.mem_map.mpr ⟨z,hz,rfl⟩)

end Mixed

def radius (m : Nat) : Rat := (9/8 : Rat)^(4096*m)

theorem radius_ge_one (hm : 0 < m) : 1 ≤ radius m := by
  have h := Capacity.readout_zero hm (x := 1) (by decide)
  exact Rat.le_trans (by decide +kernel : (1 : Rat) ≤ 2^18 * 1) (Rat.le_of_lt h)

theorem concrete_peak (hn : 3 ≤ n) {k : Nat} (hm : 0 < m) (hkm : k ≤ m^3) :
    Peak (Lift.Mixed.SlotStep (model hn)) k (fun z => (2 : Rat)^18 * z.a < radius m) :=
  Spin.Mixed.peak (concrete (by omega)) hm hkm

/-- The archived certificate and its losses refer to the same actual output
    row. The budget counts paid operations, not source or wiring records. -/
theorem certified_ports (hn : 3 ≤ n) (hm : 0 < m) {x : Nat → Bool} {gs : List (Gate n)}
    {s : Store (Val n)} (hrun : run x gs = some s) (cap : gs.countP Lift.Mixed.fee ≤ m^3) :
    ∀ p u, s.out p = some u → ∃ i A c,
      (Lift.Mixed.net x gs).ports.out p = some i ∧ i < (Lift.Mixed.net x gs).rows.length ∧
      read (Lift.Mixed.alg (model hn) (scalar (radius m))) (Lift.Mixed.net x gs).rows i = some A ∧
      Lift.Mixed.Cert (model hn) (scalar (radius m)) u A c ∧
      ∀ z ∈ (model hn).slots c, (2 : Rat)^18 * z.a < radius m := by
  obtain ⟨d,hd,ev⟩ := Lift.Mixed.history (concrete_laws hn (radius_ge_one hm)) hrun
  intro p u hp
  obtain ⟨i,A,c,hi,hl,ha,_,hc,h⟩ := hd.all_ports p u hp
  refine ⟨i,A,c,hi,hl,ha,h,?_⟩
  intro z hz
  exact concrete_peak hn hm cap _ _ _ ev (by rw [fee_count]; exact Nat.le_refl _)
    z (List.mem_flatMap.mpr ⟨c,hc,hz⟩)

#print axioms Mixed.move_a
#print axioms concrete_peak
#print axioms certified_ports

end CCV.Spin
