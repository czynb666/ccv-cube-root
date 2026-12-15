import CCV.MixedStatic.Compile
import CCV.MixedProbe.Depth

namespace CCV.MixedStatic
open Sharing Words MixedSchedule
open Encoding.Extra.Mixed (Data)
open MixedInput (inputs)
open MixedSchedule.Route (PanelWires)

variable {α β : Type} {v : Trace} {z d N M n : Nat}

/-- Independent of the output interpretation, including on rejected tapes. -/
def AllGates (v : Trace) (z d : Nat) (p : Build α) (N : Nat) :=
  Spec v z p N fun _ => ∀ i, i < N → v.dep (z+i) ≤ d

private theorem pure_gates (x : α) : AllGates v z d (pureB x) 0 :=
  Spec.pure (fun _ hi => (Nat.not_lt_zero _ hi).elim)

private theorem seq_gates {p : Build α} {q : α → Build β}
    (hp : AllGates v z d p N) (hq : ∀ a, AllGates v (z+N) d (q a) M) :
    AllGates v z d (seqB p q) (N+M) := by
  refine Spec.seq hp ?_
  intro a ha
  refine Spec.map (hq a) ?_
  intro _ hb i hi
  by_cases h : i < N
  · exact ha i h
  · have ht := hb (i-N) (by omega)
    rwa [Nat.add_assoc, Nat.add_sub_of_le (Nat.le_of_not_lt h)] at ht

private theorem par_gates {f : Nat → Build α}
    (hf : ∀ i, i < n → AllGates v (z+i*N) d (f i) N) :
    AllGates v z d (parB n N f) (n*N) := by
  refine (Spec.par (p := f) (b := z) (k := n) (n := N) (v := v)
    (fun i _ => ∀ j, j < N → v.dep (z+i*N+j) ≤ d) hf).map ?_
  intro _ h i hi
  obtain ⟨hr,hc,he,_⟩ := parB_decode (k := n) (n := N) z f hi
  rw [he]
  exact h _ hr _ hc

private theorem lit_gates (b : Bool) : AllGates v z d (treeLitB b) 1 := by
  intro h
  obtain ⟨hs,hv,ha⟩ := treeLitB_spec (v := v) (b := z) (ρ := fun _ => false) b h
  refine ⟨hs,hv,?_⟩
  intro i hi
  have h : i = 0 := by omega
  subst i
  exact Nat.le_trans ha.depth (Nat.zero_le _)

private theorem zero_gates : AllGates v z d zeroPortB 2 :=
  seq_gates (M := 1) (lit_gates false) fun _ =>
    seq_gates (M := 0) (lit_gates true) fun _ => pure_gates _

private theorem pair_gates {B : Nat} {f : Bool → Nat → Build Nat}
    (h : ∀ den l a, z ≤ a → AllGates v a d (f den l) N) :
    AllGates v z d (pairBitsB B N f) (pairBitsN B N) := by
  unfold pairBitsB pairBitsN MixedCoefficients.Ports.pairB
  refine seq_gates (par_gates ?_) fun _ => seq_gates (M := 0) (par_gates ?_) fun _ => pure_gates _
  · exact fun l _ => h false l _ (Nat.le_add_right ..)
  · exact fun l _ => h true l _ (by omega)

variable {m P k : Nat} {b : Data m P (k+1)} {raw : Bus} {panel : RowLayout.Grid}

theorem bit_all (hr : Rep v b.env z d (inputs m P (k+1)) raw Expr.var)
    (hp : PanelWires v b.env z d b panel) (j p : Nat) (F : Field) (den : Bool) (l : Nat) :
    AllGates v z (d+MixedProbe.delay m P (k+1)) (bitB m P k j raw panel p F den l)
      (MixedProbe.cost m P (k+1)) := by
  intro h
  have he : Exec v z (bitB m P k j raw panel p F den l z) := fun i hi => h i hi hi
  obtain ⟨hs,ha,_⟩ := (MixedProbe.probe_total hr hp (rowIndex P k p) (F.probe k)
    (Fin.last k) (query P k j p F den l)).run he
  exact ⟨hs,ha,MixedProbe.probe_all_depth hr hp he⟩

theorem static_all (hr : Rep v b.env z d (inputs m P (k+1)) raw Expr.var)
    (hp : PanelWires v b.env z d b panel) (j : Nat) :
    AllGates v z (d+staticD m P k) (staticB m P k j raw panel) (staticN m P k) := by
  rw [staticB, staticN, staticD]
  split
  · exact seq_gates (M := 0) zero_gates fun _ => pure_gates _
  · unfold tableB tableN
    refine seq_gates zero_gates fun _ => seq_gates (M := 0) (par_gates ?_) fun _ => pure_gates _
    intro i _
    apply par_gates
    intro r _
    unfold entryB entryN
    apply pair_gates
    intro den l a ha
    have hz : z ≤ a := by omega
    exact bit_all (hr.mono hz (Nat.le_refl d)) (hp.mono hz (Nat.le_refl d)) j i (column r) den l

#print axioms bit_all
#print axioms static_all

end CCV.MixedStatic
