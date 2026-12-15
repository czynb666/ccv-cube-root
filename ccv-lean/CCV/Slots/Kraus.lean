import CCV.Slots.Linear
import CCV.Slots.Step
import CCV.Spin.Tensor

namespace CCV.Slots

open CCV.Ball CCV.Spin CCV.Spin.Coordinates

variable {V : Type} [Space V] {n m L j g : Nat} {D e : Rat}

/-- A term refers to one of the two input rows. Repetition is permitted. -/
structure Term (V : Type) [Space V] where
  first : Bool
  w : Rat
  nonneg : 0 ≤ w
  c : Congruence V V

namespace Term

def pick {α : Type} (x y : α) (i : Term V) := if i.first then x else y

def act (is : List (Term V)) (A B : V → V) : V → V :=
  weightedRow (W := fun _ => V) is w c (pick A B)

theorem test_cons (i : Term V) (is : List (Term V)) (A B : V → V) (t u : V) :
    ip t (act (i :: is) A B u) =
      i.w * ip (i.c.map t) (pick A B i (i.c.map u)) + ip t (act is A B u) :=
  ip_weightedRow_cons (W := fun _ => V) c i is w _ u t

theorem test_nil (A B : V → V) (t u : V) : ip t (act [] A B u) = 0 :=
  ip_weightedRow_nil (W := fun _ => V) c w _ u t

theorem test_append (is js : List (Term V)) (A B : V → V) (t u : V) :
    ip t (act (is ++ js) A B u) = ip t (act is A B u) + ip t (act js A B u) := by
  induction is with
  | nil => rw [List.nil_append, test_nil, Rat.zero_add]
  | cons i is ih => rw [List.cons_append, test_cons, test_cons, ih, Rat.add_assoc]

def pull (b : Congruence V V) (r : Rat) (hr : 0 ≤ r) (i : Term V) : Term V where
  first := i.first
  w := r*i.w
  nonneg := Rat.mul_nonneg hr i.nonneg
  c := {
    map := fun u => i.c.map (b.map u)
    adj := fun u => b.adj (i.c.adj u)
    map_add := by intro u v; rw [b.map_add, i.c.map_add]
    map_sub := by intro u v; rw [b.map_sub, i.c.map_sub]
    pairing := by intro t u; rw [b.pairing, i.c.pairing]
  }

theorem test_pull (b : Congruence V V) (r : Rat) (hr : 0 ≤ r) (is : List (Term V))
    (A B : V → V) (t u : V) : ip t (act (is.map (pull b r hr)) A B u) =
    r * ip (b.map t) (act is A B (b.map u)) := by
  induction is with
  | nil => rw [List.map_nil, test_nil, test_nil, Rat.mul_zero]
  | cons i is ih =>
    rw [List.map_cons, test_cons, test_cons, ih, Rat.mul_add, ← Rat.mul_assoc]
    rfl

end Term

/-- Representation on the original space, uniformly for arbitrary spin inputs.
    No lifted rows, tests, or bounds occur in this definition. -/
def Kraus (R : Rep n V) (f : Mat n → Mat n → Mat n) : Prop :=
  ∃ is : List (Term V), ∀ A B, R.op (f A B) = Term.act is (R.op A) (R.op B)

namespace Kraus

variable {R : Rep n V} {f h : Mat n → Mat n → Mat n}

theorem left (R : Rep n V) : Kraus R (fun A _ => A) := by
  refine ⟨[⟨true, 1, by decide, compressCongruence R (scalar 1)⟩], ?_⟩
  intro A B; funext u; apply R.ext; intro t
  rw [Term.test_cons, Term.test_nil, Rat.add_zero]
  simp only [Term.pick, compressCongruence, R.op_one, Rat.one_mul, ↓reduceIte]

theorem right (R : Rep n V) : Kraus R (fun _ B => B) := by
  refine ⟨[⟨false, 1, by decide, compressCongruence R (scalar 1)⟩], ?_⟩
  intro A B; funext u; apply R.ext; intro t
  rw [Term.test_cons, Term.test_nil, Rat.add_zero]
  simp only [Term.pick, compressCongruence, R.op_one, Rat.one_mul, Bool.false_eq_true, ↓reduceIte]

theorem congr (hf : Kraus R f) (hh : ∀ A B, f A B = h A B) : Kraus R h :=
  (funext fun A => funext (hh A) : f = h) ▸ hf

theorem plus (hf : Kraus R f) (hh : Kraus R h) : Kraus R (fun A B => add (f A B) (h A B)) := by
  obtain ⟨is, hi⟩ := hf
  obtain ⟨js, hj⟩ := hh
  refine ⟨is ++ js, ?_⟩
  intro A B; funext u; apply R.ext; intro t
  rw [R.op_add, ip_add_right, hi, hj, Term.test_append]

theorem transform (hf : Kraus R f) (b : Congruence V V) (r : Rat) (hr : 0 ≤ r)
    (ht : ∀ A B t u, ip t (R.op (h A B) u) = r * ip (b.map t) (R.op (f A B) (b.map u))) :
    Kraus R h := by
  obtain ⟨is, hi⟩ := hf
  refine ⟨is.map (Term.pull b r hr), ?_⟩
  intro A B; funext u; apply R.ext; intro t
  rw [ht, hi, Term.test_pull]

theorem scale (hf : Kraus R f) {r : Rat} (hr : 0 ≤ r) : Kraus R (fun A B => scl r (f A B)) := by
  apply hf.transform (compressCongruence R (scalar 1)) r hr
  intro A B t u
  simp only [compressCongruence, R.op_one, R.op_scl, ip_smul_right]

theorem sandwich (hf : Kraus R f) (S : Mat n) : Kraus R (fun A B => compress S (f A B)) := by
  apply hf.transform (compressCongruence R S) 1 (by decide)
  intro A B t u
  rw [R.op_compress, R.op_sa S, Rat.one_mul]; rfl

theorem grade {hn : 2 ≤ n} (hf : Kraus (concrete hn) f) :
    Kraus (concrete hn) (fun A B => hat (f A B)) := by
  apply hf.transform (Tensor.hatCongruence n) 1 (by decide)
  intro A B t u
  rw [Tensor.op_hat, Tensor.sign_sa, Rat.one_mul]; rfl

theorem change {A B X Y : Mat n} {δ : Rat} (hf : Kraus R f)
    (hu : Upper 2 (R.op (f (scalar 1) (scalar 1))))
    (ha : Near δ (R.op A) (R.op X)) (hb : Near δ (R.op B) (R.op Y)) :
    RowChange D δ (R.op (f A B)) (R.op (f X Y)) := by
  obtain ⟨is, hi⟩ := hf
  rw [hi, hi]
  rw [hi, show R.op (scalar 1) = id from funext R.op_one] at hu
  apply RowChange.linear (W := fun _ => V) Term.c (fun i _ => i.nonneg)
  · intro i _; unfold Term.pick; split <;> assumption
  · unfold Term.act Term.pick at hu
    simpa only [ite_self] using hu

theorem aligned {R : Rep (m+1) V} {f : Mat (m+1) → Mat (m+1) → Mat (m+1)}
    {A B s z : Mat (m+1)} {a b : Table L m} (hf : Kraus R f)
    (hc : ∀ k, k ≤ L → Centered (f (a.coeff k) (b.coeff k)))
    (ha : Aligned R D e j A a s) (hb : Aligned R D e j B b z) :
    Aligned R D e j (f A B) (Table.pack L (fun k => f (a.coeff k) (b.coeff k))) (f s z) := by
  obtain ⟨is, hi⟩ := hf
  let U (x y : Mat (m+1)) : Term V → Mat (m+1) := Term.pick x y
  have hw : ∀ i ∈ is, i.w ≥ 0 := fun i _ => i.nonneg
  have eq (x y : Mat (m+1)) : R.op (f x y) = weightedRow (W := fun _ => V)
      is Term.w Term.c (fun i => R.op (U x y i)) := by
    rw [hi]; unfold Term.act U Term.pick; simp only [apply_ite R.op]
  apply Aligned.of_pack hc
  · apply linear_series R is Term.w Term.c (U A B) (fun i k => U (a.coeff k) (b.coeff k) i)
      (U s z) hw (eq _ _) (fun _ _ => eq _ _) (eq _ _)
    intro i _; unfold U Term.pick; split
    · exact ha.series
    · exact hb.series
  · apply linear_center R is Term.w Term.c (U A B) (U (a.coeff 0) (b.coeff 0)) hw (eq _ _) (eq _ _)
    intro i _; unfold U Term.pick; split
    · exact ha.center
    · exact hb.center

end Kraus

#print axioms Kraus.plus
#print axioms Kraus.scale
#print axioms Kraus.sandwich
#print axioms Kraus.grade
#print axioms Kraus.change
#print axioms Kraus.aligned

end CCV.Slots
