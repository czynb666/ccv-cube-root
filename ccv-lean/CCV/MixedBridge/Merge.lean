import CCV.MixedBridge.Loop
import CCV.MixedStatic.Static
import CCV.MixedInvRoute.Base
import CCV.MixedCoefficients.PortTree
import CCV.MixedCoefficients.ArithmeticTree

namespace CCV.MixedBridge.Merge
open MixedSeries MixedCoefficients MixedClear MixedSchedule MixedTensor Sharing
open MixedInvRoute (Col)
open MixedStatic (staticSystem fractionSlice)
open MixedCoefficients.Ports (plusB plusD plusN plus_spec)

variable {n i r l b a d N D k j P : Nat} {v : Trace} {ρ : Env}
  {rs : List (Slots.Mix.Node (k+1))} {f : Tape P (k+1)}

def Split (x y z : Fraction) := (x = z ∧ y = fzero) ∨ (x = fzero ∧ y = z)

theorem Split.merge {x y z : Fraction} (h : Split x y z) : fadd x y = z := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact fadd_zero _
  · exact fzero_add _

def partialRow (j P t i c : Nat) (Y : Nat → FMat (k+1)) : Option (Slots.Mix.Node (k+1)) → FSlice
  | some (.un .inv p) => row j Y P t i c (some (.un .inv p))
  | _ => {}

def delta (P k j : Nat) (rs : List (Slots.Mix.Node (k+1))) (f : Tape P (k+1)) : Nat → FSlice :=
  onFlat (pad P) k fun t i c => partialRow j (pad P) t i c
    (fun p => MixedCoefficients.load (MixedSchedule.bits P (k+1)) (rowWords f p)) rs[i]?

theorem parts (j : Nat) (rs : List (Slots.Mix.Node (k+1))) (f : Tape P (k+1))
    (hi : i < variables P (k+1)) :
    let A := staticSystem P k j rs
    let B := delta P k j rs f
    let C := MixedBridge.entries P k j rs f
    A.u i = C.u i ∧ (∀ r, Split (A.A i r) ((B i).A r) (C.A i r)) ∧
      ∀ r l, (B i).Q r l = C.Q i r l := by
  obtain ⟨t,p,c,_,hp,hc,rfl⟩ := address_cases (P := pad P) (k := k) (L := degree P (k+1))
    (Nat.le_max_left ..) hi
  let s := start (pad P) k t p + c
  change (fractionSlice (staticSystem P k j rs) s).u = (fractionSlice (MixedBridge.entries P k j rs f) s).u ∧
    (∀ r, Split ((fractionSlice (staticSystem P k j rs) s).A r) ((delta P k j rs f s).A r)
      ((fractionSlice (MixedBridge.entries P k j rs f) s).A r)) ∧
    ∀ r l, (delta P k j rs f s).Q r l = (fractionSlice (MixedBridge.entries P k j rs f) s).Q r l
  unfold s
  rw [MixedStatic.staticSystem_at hp hc, MixedStatic.entries_at f hp hc,delta,onFlat_at _ hp hc]
  cases h : rs[p]? with
  | none => exact ⟨rfl,fun _ => .inl ⟨rfl,rfl⟩,fun _ _ => rfl⟩
  | some q =>
    cases q with
    | src o => cases o <;> exact ⟨rfl,fun _ => .inl ⟨rfl,rfl⟩,fun _ _ => rfl⟩
    | bin => exact ⟨rfl,fun _ => .inl ⟨rfl,rfl⟩,fun _ _ => rfl⟩
    | un o p => cases o with
      | lin => exact ⟨rfl,fun _ => .inl ⟨rfl,rfl⟩,fun _ _ => rfl⟩
      | inv => exact ⟨rfl,fun _ => .inr ⟨rfl,rfl⟩,fun _ _ => rfl⟩

abbrev Emit := Nat → Col → Build Port

def combine (n b N : Nat) (x : MixedBridge.Ports) (make : Emit) : Build MixedBridge.Ports :=
  let t := N + plusN b
  seqB (parB n (n*t) fun i => parB n t fun r =>
    seqB (make i (.A r)) (plusB b (x.A i r))) fun A =>
  seqB (parB n (n*(n*N)) fun i => parB n (n*N) fun r =>
    parB n N fun l => make i (.Q r l)) fun Q =>
  pureB ⟨x.u,A,Q⟩

def count (n b N : Nat) := n*(n*(N+plusN b)) + n*(n*(n*N))

theorem combine_size (n b N : Nat) (x : MixedBridge.Ports) (make : Emit) (a : Nat) :
    (combine n b N x make a).size = count n b N := rfl

def Emits (v : Trace) (ρ : Env) (a d n b N : Nat) (make : Emit) (y : Nat → FSlice) :=
  ∀ i, i < n → ∀ col : Col, ∀ a', a ≤ a' →
    Spec v a' (make i col) N (fun p => Entry v ρ (a'+N) d b p (col.read (y i)))

theorem combine_spec {x : MixedBridge.Ports} {make : Emit} {X Z : System Fraction} {Y : Nat → FSlice}
    (h : ∀ i, i < n → X.u i = Z.u i ∧ (∀ r, Split (X.A i r) ((Y i).A r) (Z.A i r)) ∧
      ∀ r l, (Y i).Q r l = Z.Q i r l)
    (hz : SmallInput n b Z) (hx : Inputs v ρ a d n b x X) (hy : Emits v ρ a d n b N make Y) :
    Spec v a (combine n b N x make) (count n b N) (fun p =>
    Inputs v ρ (a+count n b N) (d+plusD b) n b p Z) := by
  let t := N + plusN b
  let E := a+count n b N
  let V := Entry v ρ E (d+plusD b) b
  have he : a+n*(n*t) ≤ E := by unfold E count t; omega
  have he' : a+n*(n*t)+n*(n*(n*N)) ≤ E := Nat.le_of_eq (Nat.add_assoc ..)
  unfold combine count
  refine Spec.seq (Spec.par (fun i (p : Nat → Port) => ∀ r, r < n → V (p r) (Z.A i r)) ?_) ?_
  · intro i hi
    apply Spec.par (fun r p => V p (Z.A i r))
    intro r hr
    let a' := a+i*(n*t)+r*t
    have up : a ≤ a' := by unfold a'; omega
    have last : a'+t ≤ E := Nat.le_trans (Mantissa.end_lane hr _ _)
      (Nat.le_trans (Mantissa.end_lane hi _ _) he)
    refine Spec.seq (hy i hi (.A r) a' up) ?_
    intro y e
    have ht := (h i hi).2.1 r
    have h0 := hz.linear i hi r hr
    have hl : ShortEntry b (X.A i r) ∧ ShortEntry b ((Y i).A r) := by
      rcases ht with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> rw [h₁,h₂]
      · exact ⟨h0,(Good.zero _).small⟩
      · exact ⟨(Good.zero _).small,h0⟩
    have hm := plus_spec ((hx.A i hi r hr).mono (Nat.le_trans up (Nat.le_add_right _ N))
      (Nat.le_refl d)) e hl.1 hl.2 (ht.merge.symm ▸ h0)
    apply hm.map
    intro z hz'
    rw [← ht.merge]
    exact hz'.mono (Nat.le_trans (Nat.le_of_eq (Nat.add_assoc ..)) last) (Nat.le_refl _)
  intro A hA
  refine SeriesDag.matrixAlias_spec (Spec.par (fun i (p : Nat → Nat → Port) =>
    ∀ r, r < n → ∀ l, l < n → V (p r l) (Z.Q i r l)) ?_) ?_
  · intro i hi
    apply Spec.par (fun r (p : Nat → Port) => ∀ l, l < n → V (p l) (Z.Q i r l))
    intro r hr
    apply Spec.par (fun l p => V p (Z.Q i r l))
    intro l hl
    have a1 := Nat.le_trans (Mantissa.end_lane hi _ _) he'
    have a2 := Nat.le_trans (Mantissa.end_lane hr _ _) a1
    have a3 := Nat.le_trans (Mantissa.end_lane hl _ _) a2
    apply (hy i hi (.Q r l) _ (by omega)).map
    intro q hq
    rw [← (h i hi).2.2 r l]
    exact hq.mono a3 (Nat.le_add_right _ _)
  · intro Q hQ
    refine ⟨?_,hA,hQ⟩
    intro i hi
    rw [← (h i hi).1]
    exact (hx.u i hi).mono (Nat.le_add_right _ _) (Nat.le_add_right _ _)

#print axioms parts
#print axioms combine_size
#print axioms combine_spec

end CCV.MixedBridge.Merge
