import CCV.MixedSchedule.Base
import CCV.Series.Width

namespace CCV.MixedSchedule

open Spin

variable {P a i j : Nat}

def ValidCell (P : Nat) (u : Coordinates.Data a) : Prop :=
  ∀ c, Series.Fits (bits P (a+1)) (stages P + 4) (component u c)

def snapshot (P : Nat) (y : Nat → Coordinates.Data a) : Bank P (a+1) :=
  fun i => packCell P (y i)

def receive (b : Bank P (a+1)) (i : Nat) : Coordinates.Data a :=
  if h : i < pad P then loadCell (b ⟨i,h⟩) else Coordinates.encode (scalar 0)

theorem component_decode (v : Cell P (a+1)) (c : Fin (a+1)) :
    component (loadCell v) c = Series.decode (bits P (a+1)) (v c).toInt := by
  cases c using Fin.cases <;> simp [component, loadCell]

theorem component_inj {v u : Coordinates.Data a} (h : ∀ c, component u c = component v c) : u = v := by
  exact Prod.ext (h 0) (funext fun i => by simpa [component] using h i.succ)

theorem component_zero (c : Fin (a+1)) :
    component (Coordinates.encode (scalar 0)) c = 0 := by
  cases c using Fin.cases <;> simp [component, Coordinates.encode, scalar]

theorem valid_zero (P a : Nat) : ValidCell P (Coordinates.encode (scalar (n := a+1) 0)) := by
  intro c
  rw [component_zero]
  have hp : 0 ≤ (2 : Rat)^(stages P + 4) := Rat.pow_nonneg (by decide)
  exact (Series.grid_zero _).fits ⟨by grind, hp⟩

theorem packed_int {v : Coordinates.Data a} (h : ValidCell P v) (c : Fin (a+1)) :
    (packCell P v c).toInt = Series.encode (bits P (a+1)) (component v c) := by
  have h1 := (h c).2
  unfold Series.radix at h1
  simp only [Int.natCast_pow, Int.cast_ofNat_Int] at h1
  exact BitVec.toInt_ofInt_eq_self (Nat.succ_pos _) h1.1 h1.2

theorem load_pack {v : Coordinates.Data a} (h : ValidCell P v) : loadCell (packCell P v) = v := by
  apply component_inj
  intro c
  rw [component_decode, packed_int h]
  exact (h c).1

theorem signed_int {w : Nat} (v : BitVec w) : Series.Signed w v.toInt := by
  have h : v.toInt ≤ 2^(w-1) - 1 := BitVec.toInt_le
  have l := v.le_toInt
  unfold Series.Signed Series.radix
  simp only [Int.natCast_pow, Int.cast_ofNat_Int]
  omega

theorem encode_decoded (p : Nat) (z : Int) : Series.encode p (Series.decode p z) = z := by
  apply Series.encode_of_cast
  rw [Series.decode, Rat.div_mul_cancel (Rat.ne_of_gt (Rat.pow_pos (by decide)))]

theorem valid_load (v : Cell P (a+1)) : ValidCell P (loadCell v) := by
  intro c
  rw [component_decode, Series.Fits, encode_decoded]
  exact ⟨rfl, signed_int (v c)⟩

theorem pack_load (v : Cell P (a+1)) : packCell P (loadCell v) = v := by
  funext c
  rw [packCell, component_decode, encode_decoded, BitVec.ofInt_toInt]

theorem snapshot_receive (b : Bank P (a+1)) : snapshot P (receive b) = b := by
  funext i
  rw [snapshot, receive, dite_eq_left i.isLt, pack_load]

theorem receive_snapshot {y : Nat → Coordinates.Data a}
    (hv : ∀ i, i < pad P → ValidCell P (y i))
    (hz : ∀ i, pad P ≤ i → y i = Coordinates.encode (scalar 0)) : receive (snapshot P y) = y := by
  funext i
  rw [receive]
  split
  next hi => exact load_pack (hv i hi)
  next hi => exact (hz i (Nat.le_of_not_lt hi)).symm

theorem received_int (b : Bank P (a+1)) (i : Fin (pad P)) (c : Fin (a+1)) :
    Series.encode (bits P (a+1)) (component (receive b i) c) = (b i c).toInt := by
  rw [receive, dite_eq_left i.isLt, component_decode, encode_decoded]

theorem received_grid (b : Bank P (a+1)) (i : Nat) :
    Congruence.OnGrid (bits P (a+1)) (Coordinates.decode (receive b i)) := by
  have h : ValidCell P (receive b i) := by
    rw [receive]; split
    · exact valid_load _
    · exact valid_zero P a
  have hg (c : Fin (a+1)) : Series.Grid (bits P (a+1)) (component (receive b i) c) :=
    Series.grid_iff.mpr ⟨_, (h c).1.symm⟩
  let y := receive b i
  let z : Z (a+1) := fun k => if hl : k.val < a then y.2 ⟨k.val,hl⟩ else 0
  have hz (k : Fin (a+1)) : Series.Grid (bits P (a+1)) (z k) := by
    unfold z; split
    next hk => simpa only [component, Fin.cases_succ] using hg (Fin.succ ⟨k.val,hk⟩)
    next => exact Series.grid_zero _
  refine ⟨hg 0, ?_⟩
  intro k
  change Series.Grid _ (z k - Four.spike (Fin.last a) (Four.sum z) k)
  apply (hz k).sub
  unfold Four.spike; split
  · unfold Four.sum
    induction List.finRange (a+1) with
    | nil => exact Series.grid_zero _
    | cons j js ih => exact (hz j).add ih
  · exact Series.grid_zero _

#print axioms packed_int
#print axioms load_pack
#print axioms snapshot_receive
#print axioms receive_snapshot
#print axioms received_int
#print axioms received_grid

end CCV.MixedSchedule
