import CCV.Mantissa.Compiled
import CCV.Defect.Packed
import CCV.Replay.Word

namespace CCV.Mantissa
open Words Sharing Replay Defect

variable {B j k n : Nat} {x : Rat}

theorem Rep.precision (h : Rep B j k n x) : 1 ≤ B := by
  have hl := h.2.1
  have hu := h.2.2.1
  cases B <;> simp_all

/-- No extra `InRange` premise: the top bin of `Stored` may contain
    values above `2^j`. The normalized representation is still unique. -/
theorem Rep.canonical (h : Rep B j k n x) : pack B j x = (k,n) := by
  have hb := h.precision
  let e := (k : Int) - j
  let u := sigPow e / (2 : Rat)^(B-1)
  have hp : 0 < u := Rat.mul_pos (sigPow_pos _) (Rat.inv_pos.mpr (Rat.pow_pos (by decide)))
  have he : (2 : Rat)^(B-1)*u = sigPow e := by
    rw [Rat.mul_comm]
    exact Rat.div_mul_cancel (Rat.ne_of_gt (Rat.pow_pos (by decide)))
  have hx : (n : Rat)*u = x := h.2.2.2.symm
  have lo := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr h.2.1) (Rat.le_of_lt hp)
  have hi := Rat.mul_lt_mul_of_pos_right (Rat.natCast_lt_natCast.mpr h.2.2.1) hp
  rw [Rat.natCast_pow, Rat.natCast_ofNat, he, hx, ← sigExp_ge_iff h.pos] at lo
  rw [Rat.natCast_pow, Rat.natCast_ofNat, hx,
    show (2 : Rat)^B = 2^(B-1)*2 by rw [← Rat.pow_succ, Nat.sub_add_cancel hb],
    Rat.mul_comm _ 2, Rat.mul_assoc, he, Rat.mul_comm 2, ← sigPow_succ,
    ← Rat.not_le, ← sigExp_ge_iff h.pos] at hi
  have exp : sigExp x = e := by omega
  have hm := (h.stored.exact hb h.pos).trans hx.symm
  rw [truncSig_eq, exp] at hm
  have em : sigMant B x = n := by
    have ec : (sigMant B x : Rat) * u = (n : Rat) * u := hm
    apply Nat.le_antisymm <;> apply Rat.natCast_le_natCast.mp <;>
      apply Rat.le_of_mul_le_mul_right _ hp <;> rw [ec] <;> exact Rat.le_refl
  rw [pack,exp,em,show e + (j : Int) = (k : Int) by unfold e; omega, Int.toNat_natCast]

def field (o : Nat) : Bus := fun i => o+i

def pinsAt (B o : Nat) : Reg := (field o, field (o+B))

def pins (B : Nat) : Reg := pinsAt B 0

/-- Little-endian mantissa followed by little-endian exponent. This is the
    external representation, not an input to the iterative builder. -/
def serialize (B j : Nat) (x : Rat) : List Bool :=
  let w := pack B j x
  word B w.2 ++ word (expWidth j) w.1

theorem serialize_length (B j : Nat) (x : Rat) : (serialize B j x).length = B + expWidth j := by
  simp [serialize]

private theorem num_val {ρ : Env} {u : Word} (xs : List Bool)
    (he : ∀ i, i < xs.length → (u i).eval ρ = xs[i]?.getD false) : val ρ xs.length u = num xs := by
  induction xs generalizing u with
  | nil => rfl
  | cons a xs ih =>
    have h0 : (u 0).eval ρ = a := he 0 (Nat.succ_pos _)
    have ht : val ρ xs.length (fun i => u (1+i)) = num xs := by
      apply ih
      intro i hi
      rw [Nat.add_comm 1 i]
      exact he (i+1) (Nat.succ_lt_succ hi)
    rw [List.length_cons, Nat.add_comm xs.length, Wire.split_val, ht, num_cons]
    simp only [val, h0, Nat.pow_zero, Nat.one_mul, Nat.zero_add, Nat.pow_one]

variable {o base w : Nat} {xs : List Bool}

theorem read_field (left right : List Bool) (ho : left.length = o) (hw : o+w ≤ base)
    (he : xs = left ++ word w n ++ right) (hn : n < 2^w) :
    DivBus (inputsDag base) w 0 (field o) ∧ busValue (inputsDag base) xs w (field o) = n := by
  have lt : ∀ i, i < w → o+i < base := fun i hi => Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi o) hw
  refine ⟨fun i hi => ⟨lt i hi, Nat.le_of_eq ((inputsDag base).depth_inp (lt i hi) rfl)⟩,?_⟩
  have h := num_val (ρ := (inputsDag base).eval xs) (u := fun i => .var (o+i)) (word w n) (by
    intro i hi
    change (inputsDag base).eval xs (o+i) = _
    have hi' : i < w := by simpa only [length_word] using hi
    rw [(inputsDag base).eval_inp xs (lt i hi') rfl, he, List.append_assoc,
      List.getElem?_append_right (by omega), ho, Nat.add_sub_cancel_left, List.getElem?_append_left hi])
  rw [length_word, num_word hn] at h
  exact h

theorem load_register (left right : List Bool) (ho : left.length = o)
    (hw : o+B+expWidth j ≤ base) (he : xs = left ++ serialize B j x ++ right)
    (h : Stored B j x) : RegAt (inputsDag base) xs 0 B j (pinsAt B o) x := by
  obtain ⟨k,n,hr⟩ := stored_iff_rep.mp h
  simp only [serialize,hr.canonical] at he
  obtain ⟨an,en⟩ := read_field left (word (expWidth j) k ++ right) ho
    (Nat.le_trans (Nat.le_add_right _ _) hw) (xs := xs)
    (by simpa only [List.append_assoc] using he) hr.fit.2
  obtain ⟨ak,ek⟩ := read_field (left ++ word B n) right (by simp [ho]) hw (xs := xs)
    (by simpa only [List.append_assoc] using he) hr.fit.1
  refine ⟨an,ak,?_⟩
  dsimp only [pinsAt]
  rw [en,ek]
  exact hr

theorem stored_inputs (h : Stored B j x) :
    RegAt (inputsDag (B+expWidth j)) (serialize B j x) 0 B j (pins B) x := by
  exact load_register [] [] (o := 0) rfl (base := B+expWidth j) (by omega)
    (xs := serialize B j x) (by simp) h

/-- A common external bias can be fixed for the whole run. -/
theorem fixed_inputs {h : Nat} (hj : j ≤ h) (hs : Stored B j x) :
    RegAt (inputsDag (B+expWidth h)) (serialize B h x) 0 B h (pins B) x := by
  apply stored_inputs
  obtain ⟨e,n,hl,hu,hn⟩ := hs
  exact ⟨e,n,by omega,by omega,hn⟩

theorem RegAt.canonical {D : Dag} {d : Nat} {r : Reg} (h : RegAt D xs d B j r x) :
    (busValue D xs (expWidth j) r.2, busValue D xs B r.1) = pack B j x :=
  h.2.2.canonical.symm

#print axioms Rep.canonical
#print axioms serialize_length
#print axioms stored_inputs
#print axioms fixed_inputs
#print axioms RegAt.canonical

end CCV.Mantissa
