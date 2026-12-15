import CCV.HistoryVerifier.Program

namespace CCV.HistoryVerifier.Prog
open Replay

variable {S I A : Type} [Reg A]

/-- A suspended caller and a single response machine. On return, perform
    the caller's local transition with the bit and discard all scratch. -/
structure Client (S I A : Type) where
  load : S → Prog I
  charge : S → Nat
  resume : S → I → S ⊕ A
  usage : ∀ s, Usage (charge s)

namespace Client

def server (m : Client S I A) (s : S) : Prog A where
  Cfg := (Σ s, (m.load s).Cfg) ⊕ A
  start := .inl ⟨s, (m.load s).start⟩
  step
    | .inr _ => none
    | .inl ⟨v, x⟩ => match (m.load v).step x with
      | some y => some (.inl ⟨v, y⟩)
      | none => ((m.load v).read x).map fun i => match m.resume v i with
        | .inl t => .inl ⟨t, (m.load t).start⟩
        | .inr a => .inr a
  cost
    | .inl ⟨v, x⟩ => m.charge v + (m.load v).cost x
    | .inr _ => width A
  read
    | .inl _ => none
    | .inr a => some a
  usage
    | .inl ⟨v, x⟩ => (m.usage v).merge ((m.load v).usage x)
    | .inr _ => .fixed _

/-- Stuttering simulation from the original unvirtualized machine.
    `decode` and the reference configurations occur only in this proof. -/
theorem simulate {D : Type} (m : Client S I A) (decode : S → D)
    {step : D → Option D} {cost : D → Nat} {w b c : Nat} {d z : D} {a : A}
    (r : Run step cost w d z) (hz : step z = none)
    (pay : ∀ v, m.charge v ≤ cost (decode v) + c)
    (serve : ∀ v, ∃ i, (m.load v).Runs b i ∧
      (∀ t, step (decode v) = some t → ∃ u, m.resume v i = .inl u ∧ decode u = t) ∧
      (decode v = z → m.resume v i = .inr a))
    {s : S} (hs : decode s = d) :
    (m.server s).Runs (w+c+b+width A) a := by
  let W := w+c+b+width A
  let p := m.server s
  let entry (v : S) : p.Cfg := .inl ⟨v, (m.load v).start⟩
  have segment (v : S) (i : I) (h : (m.load v).Runs b i) (l : cost (decode v) ≤ w) :
      ∃ x, Run p.step p.cost W (entry v) (.inl ⟨v, x⟩) ∧
        (m.load v).step x = none ∧ (m.load v).read x = some i := by
    obtain ⟨x, run, he, hi⟩ := h
    refine ⟨x, run.map (step' := p.step) (cost' := p.cost) (b' := W)
      (fun y => .inl ⟨v, y⟩) (fun y z e => by simp [p, server, e]) ?_, he, hi⟩
    intro y hy
    change m.charge v + (m.load v).cost y ≤ W
    have := pay v
    unfold W; omega
  have main (v : S) (e : decode v = d) : Run p.step p.cost W (entry v) (.inr a) := by
    clear hs
    induction r generalizing v with
    | refl l =>
      obtain ⟨i, h, _, done⟩ := serve v
      obtain ⟨x, rx, ex, ix⟩ := segment v i h (e ▸ l)
      exact rx.trans (.single (by simp [p, server, ex, ix, done e]) rx.end_le (Nat.le_add_left ..))
    | cons stepV l _ ih =>
      obtain ⟨i, h, go, _⟩ := serve v
      obtain ⟨x, rx, ex, ix⟩ := segment v i h (e ▸ l)
      obtain ⟨u, hu, eu⟩ := go _ (e ▸ stepV)
      exact rx.trans (.cons (by simp [p, server, entry, ex, ix, hu]) rx.end_le (ih hz serve u eu))
  exact ⟨_, main s hs, rfl, rfl⟩

#print axioms simulate

end Client
end CCV.HistoryVerifier.Prog
