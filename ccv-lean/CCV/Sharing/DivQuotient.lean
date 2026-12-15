import CCV.Sharing.DivLadder
import CCV.Sharing.DivLead

namespace CCV.Sharing
open Words Words.Bits

variable {v : Trace} {ρ : Env} {b d t W : Nat} {ax ay aq : Bus} {x y q : Word}

theorem DivLeads.mono {H b' d' : Nat} {a : (Nat → Bus) × Bus × Nat}
    (h : DivLeads v ρ b d H t W y a) (hb : b ≤ b') (hd : d ≤ d') :
    DivLeads v ρ b' d' H t W y a :=
  ⟨fun j hj => (h.unit j hj).mono hb hd, fun j => (h.test j).mono hb hd, h.zero.mono hb hd⟩

theorem divBranchB_spec {j : Nat} {a : (Nat → Bus) × Bus × Nat} (hj : j < W)
    (hx : Rep v ρ b d (divBits W) ax x) (hy : Rep v ρ b d (divBits W) ay y)
    (ha : DivLeads v ρ b d (height W) (divBits W) W y a) :
    Spec v b (divBranchB (height W) (divBits W) (rounds W) ax ay a.1 a.2.1 j)
      (divBranchN (height W) (divBits W) (rounds W))
      (fun u => Rep v ρ (b+divBranchN (height W) (divBits W) (rounds W))
        (d+divBranchD (height W) (rounds W)) (divBits W) u (branch W x y j)) := by
  rw [divBranchB, divBranchN, divBranchD, branch, ite_eq_left hj]
  refine Spec.seq (activeB_spec (ha.test j) (ha.test (j+1))) ?_
  intro c hc
  refine Spec.seq (chooseB_spec hc (hy.mono (by omega) (by omega))
    ((ha.unit j hj).mono (by omega) (by omega))) ?_
  intro u hu
  apply (fixedB_spec (height W) (j+1) (rounds W) (hx.mono (by omega) (by omega)) hu).map
  exact fun _ h => h.mono (by omega) (by omega)

theorem quotientB_spec (hx : Rep v ρ b d (divBits W) ax x) (hy : Rep v ρ b d (divBits W) ay y) :
    Spec v b (quotientB W ax ay) (quotientN W)
      (fun a => Rep v ρ (b+quotientN W) (d+quotientD W) (divBits W) a (quotient W x y)) := by
  let H := height W
  let T := divBits W
  let K := rounds W
  let B := b + divLeadN H T W
  let D := d + divLeadD H
  let M := divBranchN H T K
  dsimp only [quotientB, quotientN, quotientD, quotient]
  rw [← Nat.add_assoc b, ← Nat.add_assoc B, ← Nat.add_assoc d, ← Nat.add_assoc d]
  refine Spec.seq (divLeadB_spec H W hy) ?_
  intro a ha
  have lanes : Spec v B (parB W M (divBranchB H T K ax ay a.1 a.2.1)) (W*M)
      (fun f => ∀ j, j < W → Rep v ρ (B+W*M) (D+divBranchD H K) T (f j) (branch W x y j)) := by
    apply parWords_spec
    intro j hj
    have hb := Nat.le_add_right B (j*M)
    have hb' := Nat.le_trans (Nat.le_add_right b (divLeadN H T W)) hb
    have hd := Nat.le_add_right d (divLeadD H)
    exact divBranchB_spec hj (hx.mono hb' hd) (hy.mono hb' hd) (ha.mono hb (Nat.le_refl D))
  refine Spec.seq lanes ?_
  intro f hf
  have h := ha.mono (Nat.le_add_right B (W*M)) (Nat.le_add_right D (divBranchD H K))
  refine divPickB_spec h.test ?_ K 0
  intro j
  rw [branch]
  split
  next hj => simpa only [branch, ite_eq_left hj] using hf j hj
  next => exact fun _ _ => h.zero

theorem divRunB_spec (hx : Rep v ρ b d W ax x) (hy : Rep v ρ b d W ay y) :
    Spec v b (divRunB W ax ay) (divideN W) (fun a =>
      Rep v ρ (b+divideN W) (d+divideD W) (divBits W) a.1 (Wire.low W x) ∧
      Rep v ρ (b+divideN W) (d+divideD W) (divBits W) a.2.1 (Wire.low W y) ∧
      Rep v ρ (b+divideN W) (d+divideD W) (divBits W) a.2.2 (divide W x y)) := by
  rw [divRunB, divideN, divideD]
  refine Spec.seq (lowB_spec (divBits W) hx) ?_
  intro a ha
  refine Spec.seq (lowB_spec (divBits W) (hy.mono (Nat.le_add_right _ _) (Nat.le_refl _))) ?_
  intro c hc
  refine Spec.seq (m := 0) (quotientB_spec (ha.mono (Nat.le_add_right _ _) (Nat.le_refl _)) hc) ?_
  intro q hq
  apply Spec.pure
  exact ⟨ha.mono (by omega) (by omega), hc.mono (by omega) (by omega),
    hq.mono (by omega) (by omega)⟩

theorem divideB_full_spec (hx : Rep v ρ b d W ax x) (hy : Rep v ρ b d W ay y) :
    Spec v b (divideB W ax ay) (divideN W)
      (fun a => Rep v ρ (b+divideN W) (d+divideD W) (divBits W) a (divide W x y)) := by
  rw [divideB]
  refine Spec.seq (m := 0) (divRunB_spec hx hy) ?_
  intro a ha
  exact Spec.pure ha.2.2

theorem divideB_spec (hx : Rep v ρ b d W ax x) (hy : Rep v ρ b d W ay y) :
    Spec v b (divideB W ax ay) (divideN W)
      (fun a => Rep v ρ (b+divideN W) (d+divideD W) W a (divide W x y)) :=
  (divideB_full_spec hx hy).map (fun _ h => h.take (by have := divBits_gt W; omega))

theorem adjustB_spec (H : Nat) (hx : Rep v ρ b d t ax x) (hy : Rep v ρ b d t ay y)
    (hq : Rep v ρ b d t aq q) : Spec v b (adjustB H t ax ay aq) (adjustN H t)
      (fun a => Rep v ρ (b+adjustN H t) (d+adjustD H) t a (adjust H t x y q)) := by
  rw [adjustB, adjustN, adjustD]
  refine Spec.seq (timesLowB_spec H hq hy) ?_
  intro prod hp
  refine Spec.seq (subB_spec H (hx.mono (by omega) (by omega)) hp) ?_
  intro r hr
  refine Spec.seq (addB_spec H hr hr) ?_
  intro twice ht
  refine Spec.seq (uleB_spec H (hy.mono (by omega) (by omega)) ht) ?_
  intro c hc
  refine Spec.seq (incB_spec H (hq.mono (by omega) (Nat.le_refl d))) ?_
  intro up hu
  have hc' := hc.mono (Nat.le_add_right _ (incN H t))
    (d' := d + max (timesD H + subD H + addD H + uleD H) (incD H)) (by omega)
  apply (chooseB_spec hc' (hu.mono (by omega) (by omega)) (hq.mono (by omega) (by omega))).map
  exact fun _ h => h.mono (by omega) (by omega)

theorem nearestB_full_spec (hx : Rep v ρ b d W ax x) (hy : Rep v ρ b d W ay y) :
    Spec v b (nearestB W ax ay) (nearestN W)
      (fun a => Rep v ρ (b+nearestN W) (d+nearestD W) (divBits W) a (nearest W x y)) := by
  rw [nearestB, nearestN, nearestD, ← Nat.add_assoc b, ← Nat.add_assoc d]
  refine Spec.seq (divRunB_spec hx hy) ?_
  intro a ha
  exact adjustB_spec (height W) ha.1 ha.2.1 ha.2.2

theorem nearestB_spec (hx : Rep v ρ b d W ax x) (hy : Rep v ρ b d W ay y) :
    Spec v b (nearestB W ax ay) (nearestN W)
      (fun a => Rep v ρ (b+nearestN W) (d+nearestD W) W a (nearest W x y)) :=
  (nearestB_full_spec hx hy).map (fun _ h => h.take (by have := divBits_gt W; omega))

#print axioms divBranchB_spec
#print axioms quotientB_spec
#print axioms divideB_spec
#print axioms adjustB_spec
#print axioms nearestB_spec

end CCV.Sharing
