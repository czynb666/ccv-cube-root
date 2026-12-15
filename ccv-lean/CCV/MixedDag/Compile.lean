import CCV.MixedDag.Solve

namespace CCV.MixedDag
open Sharing Series SeriesDag MixedSeries Replay

structure WordAt (D : Dag) (xs : List Bool) (d w : Nat) (a : Bus) (z : Int) : Prop where
  bus : DivBus D w d a
  value : signedAt D xs w a = z

def VecAt (D : Dag) (xs : List Bool) (d w n : Nat) (a : Lines) (x : IVec) : Prop :=
  ∀ i, i < n → WordAt D xs d w (a i) (x i)

structure SystemAt (D : Dag) (xs : List Bool) (d w n : Nat) (p : System Bus) (F : System Int) : Prop where
  u : VecAt D xs d w n p.u F.u
  A : ∀ i, i < n → VecAt D xs d w n (p.A i) (F.A i)
  Q : ∀ i, i < n → ∀ j, j < n → VecAt D xs d w n (p.Q i j) (F.Q i j)

variable {D : Dag} {xs : List Bool} {d w m n H N b : Nat} {p : System Bus} {F : System Int}
  {v : Trace} {ρ : Env} {α : Type} {a : Lines} {x : IVec}

theorem WordAt.extend {c : Bus} {t : Int} (h : WordAt D xs d w c t) (r : Pack α) :
    Z (dagTrace (Sharing.extend D r) xs) (D.eval xs) D.size d w c t :=
  ⟨_, (h.bus.rep xs).extend r, h.value⟩

theorem VecAt.extend (h : VecAt D xs d w n a x) (r : Pack α) :
    ZVec (dagTrace (Sharing.extend D r) xs) (D.eval xs) D.size d w n a x :=
  fun i hi => (h i hi).extend r

theorem SystemAt.extend (h : SystemAt D xs d w n p F) (r : Pack α) :
    ZSystem (dagTrace (Sharing.extend D r) xs) (D.eval xs) D.size d w n p F :=
  ⟨h.u.extend r, fun i hi => (h.A i hi).extend r, fun i hi j hj => (h.Q i hi j hj).extend r⟩

theorem ZVec.read (h : ZVec (dagTrace D xs) ρ b d w n a x) (hb : b ≤ D.size) :
    VecAt D xs d w n a x := by
  intro i hi
  obtain ⟨_,hr,he⟩ := h i hi
  exact ⟨fun j hj => ⟨Nat.lt_of_lt_of_le (hr j hj).lt hb, (hr j hj).depth⟩,
    hr.signedAt_eq.trans he⟩

/-- `Built` certifies the size, safety, and exact (unrepaired) gate list. -/
theorem compile_lines {f : Build Lines}
    (h : Spec (dagTrace (compile D f) xs) D.size f N (fun y =>
      ZVec (dagTrace (compile D f) xs) ρ (D.size+N) d w n y x)) :
    Mantissa.Built D f N ∧ VecAt (compile D f) xs d w n (f D.size).out x := by
  obtain ⟨hn,hs,hg,hr⟩ := compile_spec (d := D) (p := f) (x := xs) h
  exact ⟨⟨hn,hs,hg⟩, hr.read (Nat.le_of_eq hn.symm)⟩

theorem compile_solve (h : Bounds m n H F) (hp : SystemAt D xs d (workWidth n H) n p F) :
    let f := solveB m n H p
    Mantissa.Built D f (solveN n H) ∧
      VecAt (compile D f) xs (d+solveD n H) (workWidth n H) n (f D.size).out (solve m n F) := by
  intro f
  exact compile_lines (solve_spec h (hp.extend (f D.size)))

theorem compile_compact (h : Bounds m n H F) (hp : SystemAt D xs d (H+2) n p F) :
    let f := compactB m n H p
    Mantissa.Built D f (solveN n H) ∧
      VecAt (compile D f) xs (d+solveD n H) (H+2) n (f D.size).out (solve m n F) := by
  intro f
  exact compile_lines (compact_spec h (hp.extend (f D.size)))

/-- A consumer can read the addresses directly, with no copy layer. -/
theorem compact_then {tail : Lines → Build α} {P : α → Prop} (h : Bounds m n H F)
    (hp : ZSystem v ρ b d (H+2) n p F)
    (k : ∀ y, ZVec v ρ (b+solveN n H) (d+solveD n H) (H+2) n y (solve m n F) →
      Spec v (b+solveN n H) (tail y) N P) :
    Spec v b (seqB (compactB m n H p) tail) (solveN n H + N) P :=
  Spec.seq (compact_spec h hp) k

#print axioms compile_solve
#print axioms compile_compact
#print axioms compact_then

end CCV.MixedDag
