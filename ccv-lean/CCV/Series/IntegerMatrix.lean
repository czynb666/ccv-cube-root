import CCV.Series.Scaled

namespace CCV.Series

variable {B m n d p r i j : Nat} {g : Nat → Row} {q : Seq} {w : IVec}
  {A D : Mat} {P S : IMat}

def weightCodes (B : Nat) (q : Seq) : IVec := fun i => encode B (q i)

def mark (z : Int) (a j : Nat) : Int := if a = j then z else 0

/-- No rational operations occur in this matrix builder. -/
def imat (B : Nat) (g : Nat → Row) (w : IVec) : IMat := fun i j => match g i with
  | .plus | .minus => 0
  | .inv a => -mark (radix B) a j
  | .avg a b => mark (w i) a j + mark (radix B - w i) b j

def imm (m : Nat) (P S : IMat) : IMat := fun i j => isum m (fun k => P i k * S k j)

/-- At level d the stored fractional width is 2^d*B. The old S is aligned before adding. -/
def idbl (B m : Nat) (A : IMat) : Nat → IMat × IMat
  | 0 => (A, mark (radix B))
  | d+1 =>
    let (P,S) := idbl B m A d
    let T := imm m P S
    (imm m P P, fun i j => S i j * radix (2^d*B) + T i j)

def igeom (B m : Nat) (g : Nat → Row) (w : IVec) : IMat :=
  (idbl B m (imat B g w) (rounds m)).2

def Stores (m p : Nat) (P : IMat) (A : Mat) : Prop :=
  ∀ i, i < m → ∀ j, j < m → P i j = encode p (A i j)

private theorem mark_eye (B i j : Nat) : mark (radix B) i j = encode B (eye i j) := by
  unfold mark eye
  split <;> simp only [encode_one, encode_zero]

private theorem mark_scale (B i j : Nat) (x : Rat) :
    mark (encode B x) i j = encode B (x * eye i j) := by
  unfold mark eye
  split <;> simp only [Rat.mul_one, Rat.mul_zero, encode_zero]

private theorem mark_grid {x : Rat} (hx : Grid p x) (a j : Nat) : Grid p (x * eye a j) := by
  unfold eye
  split
  · rw [Rat.mul_one]; exact hx
  · rw [Rat.mul_zero]; exact grid_zero _

theorem imat_exact (hq : Quantized B m g q) :
    Stores m B (imat B g (weightCodes B q)) (mat g q) := by
  intro i hi j _
  unfold imat weightCodes mat
  cases e : g i with
  | plus | minus => exact (encode_zero _).symm
  | inv a =>
    have h : Grid B (eye a j) := by
      unfold eye
      split
      · exact grid_one _
      · exact grid_zero _
    simp only [mark_eye, h.encode_neg]
  | avg a b =>
    have h := hq i hi a b e
    have k := (grid_one B).sub h
    have e1 := (grid_one B).encode_sub h
    rw [encode_one] at e1
    simp only [← e1, mark_scale, (mark_grid h a j).encode_add (mark_grid k b j)]

theorem imm_prefix_exact (ha : MatGrid m p A) (hb : MatGrid m r D)
    (hp : Stores m p P A) (hs : Stores m r S D) (hn : n ≤ m) :
    Stores m (p+r) (imm n P S) (mm n A D) := by
  intro i hi j hj
  have hm {k : Nat} (h : k < n) := Nat.lt_of_lt_of_le h hn
  apply encode_rs
  · exact fun k hk => (ha i hi k (hm hk)).mul (hb k (hm hk) j hj)
  intro k hk
  rw [hp i hi k (hm hk), hs k (hm hk) j hj,
    (ha i hi k (hm hk)).encode_mul (hb k (hm hk) j hj)]

theorem idbl_exact (hq : Quantized B m g q) (d : Nat) :
    let U := idbl B m (imat B g (weightCodes B q)) d
    let V := dbl m (mat g q) d
    Stores m (2^d*B) U.1 V.1 ∧ Stores m (2^d*B) U.2 V.2 := by
  induction d with
  | zero =>
    simp only [Nat.pow_zero, Nat.one_mul, idbl, dbl]
    exact ⟨imat_exact hq, fun _ _ _ _ => mark_eye _ _ _⟩
  | succ d ih =>
    obtain ⟨hp, hs⟩ := dbl_grid hq d
    have hPS := imm_prefix_exact hp hs ih.1 ih.2 (Nat.le_refl m)
    simp only [idbl, dbl, Nat.pow_succ, Nat.mul_two, Nat.add_mul]
    refine ⟨imm_prefix_exact hp hp ih.1 ih.1 (Nat.le_refl m), ?_⟩
    intro i hi j hj
    have h := hs i hi j hj
    have ht := hp.mm_prefix hs (Nat.le_refl m) i hi j hj
    rw [ma, (h.mono (Nat.le_add_left _ _)).encode_add ht, h.align]
    simp only [ih.2 i hi j hj, hPS i hi j hj]

theorem igeom_exact (hq : Quantized B m g q) :
    Stores m (2^rounds m*B) (igeom B m g (weightCodes B q)) (geom m g q) :=
  (idbl_exact hq _).2

#print axioms imat_exact
#print axioms imm_prefix_exact
#print axioms idbl_exact
#print axioms igeom_exact

end CCV.Series
