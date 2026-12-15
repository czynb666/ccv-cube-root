import CCV.Mantissa.Step
import CCV.Mantissa.Weights

namespace CCV.Mantissa
open Words Sharing Replay

def RegAt (D : Dag) (xs : List Bool) (d B j : Nat) (r : Reg) (x : Rat) : Prop :=
  DivBus D B d r.1 ∧ DivBus D (expWidth j) d r.2 ∧
    Rep B j (busValue D xs (expWidth j) r.2) (busValue D xs B r.1) x

def CodeAt (D : Dag) (xs : List Bool) (d w : Nat) (a : Bus) (z : Int) : Prop :=
  DivBus D w d a ∧ (busValue D xs w a : Int) = z

structure Built {α : Type} (D : Dag) (p : Build α) (n : Nat) : Prop where
  size : (compile D p).size = D.size + n
  safe : Safe D.size (p D.size)
  gate : ∀ i, i < n → (compile D p).gate (D.size+i) = (p D.size).gate i

variable {D : Dag} {xs : List Bool} {B W j m b d : Nat} {r : Reg} {x t : Rat} {u z : Bus}
  {α : Type} {ρ : Env} {l : Int}

theorem RegAt.extend (h : RegAt D xs d B j r x) (p : Pack α) :
    Register (dagTrace (Sharing.extend D p) xs) (D.eval xs) D.size d B j r x :=
  ⟨_,_,⟨_,(h.1.rep xs).extend p,rfl⟩, ⟨_,(h.2.1.rep xs).extend p,rfl⟩,h.2.2⟩

theorem CodeAt.extend (h : CodeAt D xs d W u l) (p : Pack α) :
    Code (dagTrace (Sharing.extend D p) xs) (D.eval xs) D.size d W u l :=
  ⟨_,⟨_,(h.1.rep xs).extend p,rfl⟩,h.2⟩

theorem Code.read (h : Code (dagTrace D xs) ρ b d W u l) (hb : b ≤ D.size) :
    CodeAt D xs d W u l := by
  obtain ⟨n,hn,rfl⟩ := h
  exact ⟨(hn.read hb).1,congrArg Int.ofNat (hn.read hb).2⟩

/-- Raw fraction inputs may reside anywhere on an earlier DAG. No condition
    on the product's leading bit or the division result is required. -/
theorem compile_step (hB : 1 ≤ B) (hx : RegAt D xs d B j r x)
    (ha : DivBus D W d u) (hc : DivBus D W d z)
    (ht : Factor (busValue D xs W u) (busValue D xs W z) t) :
    let p := updateB B W j r.1 u z r.2
    Built D p (updateN B W j) ∧
      RegAt (compile D p) xs (d+updateD B W j) B (j+1) (p D.size).out (Defect.truncSig B (x*t)) := by
  let p := updateB B W j r.1 u z r.2
  let a := p D.size
  have h := step_spec hB (hx.extend a) ⟨_,(ha.rep xs).extend a,rfl⟩
    ⟨_,(hc.rep xs).extend a,rfl⟩ ht
  obtain ⟨hn,hs,hg,hr⟩ := compile_spec (d := D) (x := xs) (p := p) h
  exact ⟨⟨hn,hs,hg⟩,hr.read (Nat.le_of_eq hn.symm)⟩

variable {G : Defect.Net} {s : Bank} {Y : Defect.Values} {U : Lines}

theorem compile_weights (hg : Defect.Ordered G m) (hh : Half G m)
    (hs : ∀ i, i < m → RegAt D xs d B j (s i) (Y i)) :
    let p := weightsB G m B j s
    Built D p (weightsN m B j) ∧ ∀ i, i < m →
      CodeAt (compile D p) xs (d+weightsD B j) B ((p D.size).out i)
        (Series.weightCodes B (Defect.weights G B Y) i) := by
  let p := weightsB G m B j s
  have h := weights_spec hg hh (s := s) (Y := Y) (fun i hi => (hs i hi).extend (p D.size))
  obtain ⟨hn,hsafe,hgate,hr⟩ := compile_spec (d := D) (x := xs) (p := p) h
  exact ⟨⟨hn,hsafe,hgate⟩,fun i hi => (hr i hi).read (Nat.le_of_eq hn.symm)⟩

theorem compile_advance (hg : Defect.Ordered G m) (hB : 1 ≤ B) (hu : Defect.tau B ≤ 1/32)
    (hs : ∀ i, i < m → RegAt D xs d B j (s i) (Y i))
    (ha : ∀ i, i < m → CodeAt D xs d (factorWidth B m) (U i)
      (numerator G m B (Series.weightCodes B (Defect.weights G B Y)) i)) :
    let p := advanceB m B j s U
    Built D p (advanceN m B j) ∧ ∀ i, i < m →
      RegAt (compile D p) xs (d+advanceD m B j) B (j+1) ((p D.size).out i)
        (Defect.advance G B (Defect.taylor G m B) Y i) := by
  let p := advanceB m B j s U
  have h := advance_spec hg hB hu (s := s) (Y := Y) (U := U)
    (fun i hi => (hs i hi).extend (p D.size)) (fun i hi => (ha i hi).extend (p D.size))
  obtain ⟨hn,hsafe,hgate,hr⟩ := compile_spec (d := D) (x := xs) (p := p) h
  exact ⟨⟨hn,hsafe,hgate⟩,fun i hi => (hr i hi).read (Nat.le_of_eq hn.symm)⟩

#print axioms compile_step
#print axioms compile_weights
#print axioms compile_advance

end CCV.Mantissa
