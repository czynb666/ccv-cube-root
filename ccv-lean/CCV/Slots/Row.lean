import CCV.Slots.Mixed
import CCV.Slots.Inverse
import CCV.Slots.Source

namespace CCV.Slots.Mix

open CCV.Ball CCV.Spin CCV.Lift
open CCV.Lift.Mixed hiding decode
open CCV.Spin.Coordinates (Data decode)

abbrev Node (n : Nat) := Row (lang n)

variable {m n L j g : Nat} {D e r : Rat}

def legal : Node n → Prop
  | .un (.lin o) _ => Valid o
  | _ => True

def point (hn : 3 ≤ n) (r : Rat) (q : Node n) (x : Nat → Mat n) : Mat n :=
  match q with
  | .src .high => scalar r
  | .src .low => scalar r⁻¹
  | .un .inv i => inv (x i)
  | .un (.lin o) i => un hn o (x i) (x i)
  | .bin o i k => bin hn o (x i) (x k)

theorem point_eval (hn : 3 ≤ n) (r : Rat) (q : Node n) (x : Nat → Mat n) :
    q.eval (alg (model hn) (scalar r)) (fun i => some (x i)) = some (point hn r q x) := by
  cases q with
  | src b =>
    cases b
    · rfl
    · exact congrArg some (inv_scalar r)
  | un o i => cases o <;> rfl
  | bin => rfl

def raw (hn : 3 ≤ m+1) (r : Rat) (q : Node (m+1)) (a : Nat → Table L m) : Table L m :=
  match q with
  | .src .high => Table.pack L (posCoeff r)
  | .src .low => Table.pack L (negCoeff r)
  | .un .inv i => (a i).inverse
  | .un (.lin o) i => Table.pack L fun j => un hn o ((a i).coeff j) ((a i).coeff j)
  | .bin o i k => Table.pack L fun j => bin hn o ((a i).coeff j) ((a k).coeff j)

variable (hn : 3 ≤ m+1)

theorem centered_un (o : Linear (m+1)) (a : Table L m) (k : Nat) (hk : k ≤ L) :
    Centered (un hn o (a.coeff k) (a.coeff k)) := by
  rw [Table.coeff_in _ hk]
  exact Coordinates.un_centered hn 1 (.lin o) _

theorem centered_bin (o : Binary (m+1)) (a b : Table L m) (k : Nat) (hk : k ≤ L) :
    Centered (bin hn o (a.coeff k) (b.coeff k)) := by
  rw [Table.coeff_in _ hk, Table.coeff_in _ hk]
  exact Coordinates.bin_centered hn 1 o _ _

theorem raw_zero (r : Rat) (q : Node (m+1)) (a : Nat → Table L m) :
    (raw hn r q a).coeff 0 = point hn r q (fun i => (a i).coeff 0) := by
  have hz := Nat.zero_le L
  cases q with
  | src b =>
    cases b
    · rw [raw, Table.coeff_pack hz (centered_scalar _)]; rfl
    · rw [raw, Table.coeff_pack hz (centered_scalar _), negCoeff, Rat.pow_zero, Rat.mul_one]; rfl
  | un o i =>
    cases o with
    | inv => exact Table.inverse_zero _
    | lin o => exact Table.coeff_pack hz (centered_un hn o _ 0 hz)
  | bin o i k => exact Table.coeff_pack hz (centered_bin hn o _ _ 0 hz)

theorem raw_aligned (p : Budget j L m g D e) (hr : 0 < r) (q : Node (m+1)) (hq : legal q)
    (x : Nat → Mat (m+1)) (a : Nat → Table L m) (s : Nat → Mat (m+1))
    (lo : Lower (1/D) ((rep hn).op (point hn r q x)))
    (low : ∀ i ∈ q.refs, Lower (1/D) ((rep hn).op (x i)))
    (ih : ∀ i ∈ q.refs, Aligned (rep hn) D e j (x i) (a i) (s i)) :
    Aligned (rep hn) D e j (point hn r q x) (raw hn r q a) (point hn (r*(9/8)) q s) := by
  cases q with
  | src b =>
    apply Aligned.pad _ lo p.err (Nat.zero_le j)
    cases b
    · apply Aligned.of_pack (fun _ _ => centered_scalar _) (positive (rep hn) hr)
      exact .seed rfl
    · apply Aligned.of_pack (fun _ _ => centered_scalar _) (negative (rep hn) hr)
      apply Chain.seed
      change (rep hn).op (negCoeff r 0) = (rep hn).op (scalar r⁻¹)
      rw [negCoeff, Rat.pow_zero, Rat.mul_one]
  | un o i =>
    have hi := ih i (by simp [Row.refs])
    cases o with
    | inv => exact hi.inverse p.pos p.err p.depth (low i (by simp [Row.refs]))
    | lin o => exact (linear_kraus hn o hq).aligned (centered_un hn o (a i)) hi hi
  | bin o i k =>
    exact (binary_kraus hn o).aligned (centered_bin hn o (a i) (a k))
      (ih i (by simp [Row.refs])) (ih k (by simp [Row.refs]))

theorem raw_change (hD : 0 < D) (r : Rat) (q : Node (m+1)) (hq : legal q)
    (y : Nat → Data m) (s : Nat → Mat (m+1))
    (ih : ∀ i ∈ q.refs, Rounded (rep hn) D g (y i) (s i)) :
    RowChange D (delta m g) ((rep hn).op (point hn r q (fun i => decode (y i))))
      ((rep hn).op (point hn r q s)) := by
  cases q with
  | src b => cases b <;> exact .source _
  | un o i =>
    have hi := ih i (by simp [Row.refs])
    cases o with
    | inv => exact hi.inv hD
    | lin o => exact (linear_kraus hn o hq).change (linear_upper hn o hq) hi.near hi.near
  | bin o i k =>
    exact (binary_kraus hn o).change (binary_upper hn o)
      (ih i (by simp [Row.refs])).near (ih k (by simp [Row.refs])).near

#print axioms point_eval
#print axioms raw_zero
#print axioms raw_aligned
#print axioms raw_change

end CCV.Slots.Mix
