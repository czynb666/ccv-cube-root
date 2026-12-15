import CCV.MixedDigits.Base
import CCV.MixedProbe.Formula

namespace CCV.MixedDigits.Dictionary
open MixedInput MixedProbe Encoding.Extra.Mixed Words

variable {m P k R : Nat} {b : Data m P (k+1)}

/-- The slot, five scalar fields, two images, load, start and both optional parents. -/
def radix (m P n : Nat) := 17 + 2^size m P n + 2^numBits P
def count (m P n : Nat) := radix m P n ^ 12

def push (R a w : Nat) := a + R*w
def pack (R : Nat) (xs : List Nat) := xs.foldr (push R) 0

private theorem pack_lt {xs : List Nat} (hx : ∀ i ∈ xs, i < R) : pack R xs < R^xs.length := by
  induction xs with
  | nil => simp [pack]
  | cons x xs ih =>
    have ht := ih (fun i hi => hx i (List.mem_cons_of_mem _ hi))
    have hm := Nat.mul_le_mul_left R ht
    rw [Nat.mul_succ] at hm
    rw [List.length_cons, Nat.pow_succ']
    change x + R * pack R xs < _
    have := hx x (by simp)
    omega

def pop (R w : Nat) : Nat → Nat
  | 0 => w % R
  | i+1 => pop R (w/R) i

private theorem unroll {a w : Nat} (ha : a < R) : push R a w / R = w := by
  rw [push, Nat.add_mul_div_left _ _ (by omega : 0 < R), Nat.div_eq_of_lt ha, Nat.zero_add]

private theorem front {a w : Nat} (ha : a < R) : push R a w % R = a := by
  rw [push, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]

def encodeOp : Option Nat → Nat
  | none => 0
  | some a => a+1
def decodeOp : Nat → Option Nat
  | 0 => none
  | a+1 => some a

def fieldsOf (u : Nat) (r : Record (k+1)) (s t : Nat) (c : Bool) (z : Nat)
    (p q : Option Nat) :=
  [u, r.tag, r.p, r.q, r.a, r.b, s, t, c.toNat, z, encodeOp p, encodeOp q]

def key (R u : Nat) (r : Record (k+1)) (s t : Nat) (c : Bool) (z : Nat) (p q : Option Nat) :=
  pack R (fieldsOf u r s t c z p q)

private def image (x y : Fin (k+1)) (s t : Nat) (i : Fin (k+1)) : Fin (k+1) :=
  let w := if i = x then s else if i = y then t else 0
  if hw : w < k+1 then ⟨w,hw⟩ else 0

/-- Only the short branch parameters participate in constructing the representative. -/
def candidate (x y : Fin (k+1)) (u : Nat) (r : Record (k+1)) (s t : Nat)
    (c : Bool) (z : Nat) (p q : Option Nat) : Option (Slots.Mix.Node (k+1)) :=
  let g := if r.tag = 12 then Model.Gate.perm (image x y s t) r.p
           else (blank r).parse.getD .pad
  let port := fun a => if g.refs[0]? = some a then p else q
  (Local.block port (Lift.Mixed.emit (fun _ => c) g) z)[u]?

theorem candidate_eq (x y : Fin (k+1)) (f : Test k) (u : Nat) (r : Record (k+1)) (s t : Nat)
    (c : Bool) (z : Nat) (p q : Option Nat) :
    f (candidate x y u r s t c z p q) = lookup x y f u r s t c z p q := rfl

def recover (x y : Fin (k+1)) (R w : Nat) :=
  let g := pop R w
  candidate x y (g 0) ⟨g 1, g 2, g 3, g 4, g 5, fun _ => 0⟩ (g 6) (g 7)
    (decide (g 8 = 1)) (g 9) (decodeOp (g 10)) (decodeOp (g 11))

private theorem op_round (p : Option Nat) : decodeOp (encodeOp p) = p := by cases p <;> rfl
private theorem bool_round (c : Bool) : decide (c.toNat = 1) = c := by cases c <;> rfl

theorem recover_key (x y : Fin (k+1)) (u : Nat) (r : Record (k+1)) (s t : Nat)
    (c : Bool) (z : Nat) (p q : Option Nat) (h : ∀ i ∈ fieldsOf u r s t c z p q, i < R) :
    recover x y R (key R u r s t c z p q) = candidate x y u r s t c z p q := by
  simp only [fieldsOf, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true] at h
  obtain ⟨hu,htg,hp,hq,ha,hb,hs,ht,hc,hz,ho,hr⟩ := h
  simp only [recover, key, fieldsOf, pack, List.foldr_cons, List.foldr_nil, pop, unroll hu,
    unroll htg, unroll hp, unroll hq, unroll ha, unroll hb, unroll hs, unroll ht, unroll hc,
    unroll hz, unroll ho, front hu, front htg, front hp, front hq, front ha, front hb,
    front hs, front ht, front hc, front hz, front ho, front hr, bool_round, op_round]
  rfl

def actual (b : Data m P (k+1)) (x y : Fin (k+1)) (r : Fin P) (u : Fin 17) :=
  key (radix m P (k+1)) u (blank (record b r)) ((record b r).images x) ((record b r).images y)
    (loadAt P (output b) r) (startAt P (output b) r) (operand P (output b) r 0)
    (operand P (output b) r 1)

private theorem operand_lt (r i : Nat) :
    encodeOp (operand P (output b) r i) < radix m P (k+1) := by
  have := Nat.two_pow_pos (size m P (k+1))
  have := Nat.two_pow_pos (numBits P)
  simp only [operand, radix]
  split
  · exact Nat.lt_of_le_of_lt (Nat.succ_le_of_lt (val_lt ..)) (by omega)
  · rw [encodeOp]; omega

theorem actual_spec (b : Data m P (k+1)) {x y : Fin (k+1)} {f : Test k} (hf : Locality x y f)
    (hb : ok b = true) (r : Fin P) (u : Fin 17) :
    actual b x y r u < count m P (k+1) ∧
    f (recover x y (radix m P (k+1)) (actual b x y r u)) = f (chunk b r)[u.val]? := by
  let R := radix m P (k+1)
  have := Nat.two_pow_pos (size m P (k+1))
  have := Nat.two_pow_pos (numBits P)
  have hu : u.val < R := by unfold R radix; omega
  have he (i : Nat) : b.field i < R :=
    Nat.lt_of_lt_of_le (val_lt _ (size m P (k+1)) _) (by unfold R radix; omega)
  have hc : (loadAt P (output b) r).toNat < R := by
    have hh := Bool.toNat_le (loadAt P (output b) r)
    unfold R radix; omega
  have hz : startAt P (output b) r < R :=
    Nat.lt_of_lt_of_le (val_lt _ (numBits P) _) (by unfold R radix; omega)
  have h : ∀ i ∈ fieldsOf u (blank (record b r)) ((record b r).images x) ((record b r).images y)
      (loadAt P (output b) r) (startAt P (output b) r) (operand P (output b) r 0)
      (operand P (output b) r 1), i < R := by
    simp only [fieldsOf, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨hu, he _, he _, he _, he _, he _, he _, he _, hc, hz, operand_lt .., operand_lt ..⟩
  refine ⟨pack_lt h, ?_⟩
  rw [actual, recover_key _ _ _ _ _ _ _ _ _ _ h]
  exact lookup_eq hf hb r u

#print axioms candidate_eq
#print axioms recover_key
#print axioms actual_spec
end CCV.MixedDigits.Dictionary
