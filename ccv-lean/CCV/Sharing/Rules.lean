import CCV.Sharing.Core

namespace CCV.Sharing
open Words Replay

variable {v : Trace} {ρ : Env} {b b' d d' w w' n m k : Nat} {α β : Type}

theorem Bit.mono {a : Nat} {e : Expr} (h : Bit v ρ b d a e) (hb : b ≤ b') (hd : d ≤ d') :
    Bit v ρ b' d' a e := ⟨Nat.lt_of_lt_of_le h.lt hb, h.eval, Nat.le_trans h.depth hd⟩

theorem Rep.mono {a : Bus} {x : Word} (h : Rep v ρ b d w a x) (hb : b ≤ b') (hd : d ≤ d') :
    Rep v ρ b' d' w a x := fun i hi => (h i hi).mono hb hd

theorem Rep.take {a : Bus} {x : Word} (h : Rep v ρ b d w a x) (hw : w' ≤ w) :
    Rep v ρ b d w' a x := fun i hi => h i (Nat.lt_of_lt_of_le hi hw)

theorem Spec.map {p : Build α} {P Q : α → Prop} (h : Spec v b p n P)
    (f : ∀ a, P a → Q a) : Spec v b p n Q := by
  intro e
  obtain ⟨hn,hs,hq⟩ := h e
  exact ⟨hn,hs,f _ hq⟩

theorem Spec.pure {a : α} {Q : α → Prop} (h : Q a) : Spec v b (pureB a) 0 Q :=
  fun _ => ⟨rfl, fun _ hi => False.elim (Nat.not_lt_zero _ hi), h⟩

theorem Spec.seq {p : Build α} {q : α → Build β} {P : α → Prop} {Q : β → Prop}
    (h : Spec v b p n P) (f : ∀ a, P a → Spec v (b+n) (q a) m Q) :
    Spec v b (seqB p q) (n+m) Q := by
  intro e
  have er : Reads v b (p b) n := by
    intro i hi hi'
    have a := e i (Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _))
      (Nat.lt_of_lt_of_le hi' (Nat.le_add_right _ _))
    simp only [seqB, ite_eq_left hi] at a
    exact a
  obtain ⟨hr,sr,ha⟩ := h er
  simp only [seqB, hr] at e ⊢
  have es : Reads v (b+n) (q (p b).out (b+n)) m := by
    intro i hi hi'
    have a := e (n+i) (Nat.add_lt_add_left hi n) (Nat.add_lt_add_left hi' n)
    simp only [ite_eq_right (show ¬ n+i < n by omega), Nat.add_sub_cancel_left, ← Nat.add_assoc] at a
    exact a
  obtain ⟨hs,ss,hq⟩ := f _ ha es
  refine ⟨congrArg (n + ·) hs, ?_, hq⟩
  intro i hi
  change i < n + (q (p b).out (b+n)).size at hi
  by_cases lt : i < n
  · simp only [ite_eq_left lt]
    exact sr i (by omega)
  · simp only [ite_eq_right lt]
    have u := ss (i-n) (by omega)
    rw [Nat.add_assoc, Nat.add_sub_of_le (Nat.le_of_not_lt lt)] at u
    exact u

theorem lane_bound {i j : Nat} (hi : i < k) (hj : j < n) : i*n + j < k*n := by
  have a := Nat.mul_le_mul_right n hi
  rw [Nat.succ_mul] at a
  omega

private theorem unpack {i j : Nat} (hj : j < n) :
    (i*n+j)/n = i ∧ (i*n+j)%n = j := by
  rw [Nat.add_comm, Nat.mul_comm i n, Nat.add_mul_div_left _ _ (by omega : 0 < n),
    Nat.div_eq_of_lt hj, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj, Nat.zero_add]
  exact ⟨rfl, rfl⟩

theorem Spec.par {p : Nat → Build α} (P : Nat → α → Prop)
    (h : ∀ i, i < k → Spec v (b+i*n) (p i) n (P i)) :
    Spec v b (parB k n p) (k*n) (fun a => ∀ i, i < k → P i (a i)) := by
  intro e
  have part (i : Nat) (hi : i < k) : (p i (b+i*n)).size = n ∧
      Safe (b+i*n) (p i (b+i*n)) ∧ P i (p i (b+i*n)).out := by
    apply h i hi
    intro j _ hj
    have a := e (i*n+j) (lane_bound hi hj) (lane_bound hi hj)
    obtain ⟨u,z⟩ := unpack (i := i) hj
    simp only [parB, u, z, ← Nat.add_assoc] at a
    exact a
  refine ⟨rfl, ?_, fun i hi => (part i hi).2.2⟩
  intro j hj
  change j < k*n at hj
  have hn : 0 < n := by
    by_cases hz : n = 0
    · simp [hz] at hj
    · omega
  have hi := (Nat.div_lt_iff_lt_mul hn).mpr hj
  have a := (part _ hi).2.1 (j%n) (by rw [(part _ hi).1]; exact Nat.mod_lt _ hn)
  rw [Nat.add_assoc, show j/n*n + j%n = j by rw [Nat.mul_comm, Nat.div_add_mod]] at a
  exact a

end CCV.Sharing
