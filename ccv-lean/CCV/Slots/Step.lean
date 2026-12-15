import CCV.Slots.Table

namespace CCV.Slots

open CCV.Ball CCV.Spin CCV.Spin.Coordinates

variable {L m j g h : Nat} {V : Type} [Space V] {D e : Rat}
    {R : Rep (m+1) V} {X s : Mat (m+1)} {a : Table L m} {y : Data m}

def delta (m g : Nat) : Rat := 2*(↑(m+1) : Rat)*(1/(g : Rat))
def charge (m g : Nat) (D : Rat) : Rat := 32*(↑(m+1) : Rat)*D^2*(1/(g : Rat))

/-- The precision constants for one pass through a list of at most j rows. -/
structure Budget (j L m g : Nat) (D e : Rat) : Prop where
  dim : 2 ≤ m+1
  grid : 0 < g
  scale : 1 ≤ D
  err : 0 ≤ e
  depth : 2*(j : Rat)*D*e ≤ 1/6
  tail : 4*D*(1/4)^(L+1) ≤ 1/(g : Rat)
  small : delta m g ≤ 1/(12*D)

namespace Budget

theorem pos (p : Budget j L m g D e) : 0 < D := by have := p.scale; grind

theorem weaken (p : Budget j L m g D e) {i : Nat} (hi : i ≤ j) : Budget i L m g D e :=
  {p with depth := subbudget p.pos p.err hi p.depth}

theorem of_precision (hn : 2 ≤ m+1) (hg : 0 < g)
    (hp : Precision j (m+1) h (L+1) D (1/(g : Rat))) (he : 0 ≤ e)
    (hc : e ≤ (↑(h+1) : Rat) * charge m g D) : Budget j L m g D e := by
  have hD := hp.scale
  have hn' := Rat.mul_nonneg (Rat.mul_nonneg (show (0 : Rat) ≤ 2 by decide)
    (Rat.natCast_nonneg (a := j))) (show 0 ≤ D by grind)
  refine ⟨hn, hg, hD, he, Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hc hn') ?_, hp.tail, hp.small⟩
  have := hp.depth
  unfold charge
  grind

end Budget

structure Rounded (R : Rep (m+1) V) (D : Rat) (g : Nat) (u : Data m) (s : Mat (m+1)) : Prop where
  near : Near (delta m g) (R.op (decode u)) (R.op s)
  endpoint : Lower (1/(3*D)) (R.op s)
  lower : Lower (1/(4*D)) (R.op (decode u))
  upper : Upper (4*D) (R.op (decode u))

theorem Rounded.pd (h : Rounded R D g y s) (hD : 0 < D) : R.PD (decode y) :=
  R.pd_of_lower (reciprocal_pos (by grind : 0 < 4*D)) h.lower

theorem Rounded.inv (h : Rounded R D g y s) (hD : 0 < D) :
    RowChange D (delta m g) (R.op (Spin.inv (decode y))) (R.op (Spin.inv s)) := by
  have hs := R.pd_of_lower (reciprocal_pos (by grind : 0 < 3*D)) h.endpoint
  exact .inverse h.near h.endpoint (R.op_sa _) (R.op_sa _)
    (R.inv_pair_of_pd (h.pd hD)).1 (R.inv_pair_of_pd hs).1

def Table.rounding (R : Rep (m+1) V) (a : Table L m) (hn : 2 ≤ m+1) (hg : 0 < g) :
    Rounding m (1/(g : Rat)) (R.op (decode (a.next g))) (eval8 (L+1) (fun k => R.op (a.coeff k))) := by
  rw [Table.next_eq, ← R.op_eval]
  exact Grid.rounding R _ hn hg a.value_centered

theorem Aligned.round (r : Aligned R D e j X a s) (p : Budget j L m g D e)
    (hl : Lower (1/D) (R.op X)) (hu : Upper D (R.op X)) : Rounded R D g (a.next g) s := by
  have est := r.estimate p.pos p.err p.depth hl hu
  have ht := Rat.le_of_lt (reciprocal_pos (Rat.natCast_pos.mpr p.grid))
  obtain ⟨hy,hlo,hw⟩ := est.rounded p.scale ht p.tail p.small (a.rounding R p.dim p.grid)
  exact ⟨hy, est.lower, hlo, hw.2⟩

/-- `s` is the raw output on exact new-scale endpoints; `z` uses rounded
    parents. The old error is charged once, independently of row depth. -/
theorem Aligned.step {z : Mat (m+1)} (r : Aligned R D e j X a s)
    (p : Budget (j+1) L m g D e) (hl : Lower (1/D) (R.op X)) (hu : Upper D (R.op X))
    (hr : Near e (R.op (decode y)) (R.op (a.coeff 0)))
    (change : RowChange D (delta m g) (R.op z) (R.op s)) :
    let u := (a.freeze y).next g
    Rounded R D g u (add s (a.defect y)) ∧
    Near (charge m g D) (diff (R.op (decode u)) (R.op z)) (R.op (a.defect y)) ∧
    Near (e + charge m g D) (R.op (decode u)) (R.op z) := by
  have out := (r.freeze hl hr).round p hl hu
  have hd : R.op (a.defect y) = diff (R.op (decode y)) (R.op (a.coeff 0)) := funext (R.op_sub _ _)
  have herr : Err e (R.op (a.defect y)) := hd.symm ▸ err_sub_iff_near.mpr hr
  have ht := Rat.le_of_lt (reciprocal_pos (Rat.natCast_pos.mpr p.grid))
  exact ⟨out, change.frozen_step p.scale ht p.small out.near herr (R.q_add s (a.defect y))⟩

#print axioms Budget.of_precision
#print axioms Rounded.inv
#print axioms Table.rounding
#print axioms Aligned.round
#print axioms Aligned.step

end CCV.Slots
