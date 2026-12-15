import CCV.MixedInvRoute.Flat

namespace CCV.MixedInvRoute
open Sharing MixedClear MixedSeries
open MixedCoefficients (fzero)

/-- The first slot of a group is linear. Subsequent slots are the
    ordered quadratic columns with the same first factor. -/
def column (r : Nat) : Nat → Col
  | 0 => .A r
  | l+1 => .Q r l

def ports (zero : Port) (slots : Nat → Nat → Nat → Port) : System Port :=
  ⟨fun _ => zero, fun p r => slots p r 0, fun p r l => slots p r (l+1)⟩

def denseB (n N : Nat) (emit : Nat → Col → Build Port) : Build (System Port) :=
  seqB emptyB fun zero =>
  seqB (parB n (n*((n+1)*N)) fun p => parB n ((n+1)*N) fun r =>
    parB (n+1) N fun l => emit p (column r l)) fun a => pureB (ports zero a)

def denseN (n N : Nat) := 2 + n*(n*((n+1)*N))

theorem dense_size (n N s : Nat) (emit : Nat → Col → Build Port) :
    (denseB n N emit s).size = denseN n N := rfl

def denseOut (n N s : Nat) (addr : Nat → Port) : System Port :=
  ports (emptyOut s) fun p r l => addr (s+2 + p*(n*((n+1)*N)) + r*((n+1)*N) + l*N)

theorem dense_out {n N s : Nat} {emit : Nat → Col → Build Port} {addr : Nat → Port}
    (h : ∀ p q a, (emit p q a).out = addr a) :
    (denseB n N emit s).out = denseOut n N s addr := by
  simp only [denseB, denseOut, seqB, pureB, parB, empty_size, empty_out, h]

variable {v : Trace} {ρ : Env} {s d B n N : Nat} {R : System Fraction}

theorem dense_spec {emit : Nat → Col → Build Port} (hz : ∀ p, R.u p = fzero)
    (he : ∀ p, p < n → ∀ q a, s ≤ a → Spec v a (emit p q) N
      (fun o => Entry v ρ (a+N) d B o (q.get R p))) :
    Spec v s (denseB n N emit) (denseN n N) (fun out =>
      Inputs v ρ (s+denseN n N) d n B out R) := by
  let endPos := s+denseN n N
  let received := fun p r l x => Entry v ρ endPos d B x ((column r l).get R p)
  rw [denseB, denseN]
  refine Spec.seq (empty_spec (ρ := ρ) (d := d) (B := B)) ?_
  intro zero hzero
  refine Spec.seq (m := 0) (Spec.par (fun p (xs : Nat → Nat → Port) =>
    ∀ r, r < n → ∀ l, l < n+1 → received p r l (xs r l)) ?_) ?_
  · intro p hp
    apply Spec.par (fun r (xs : Nat → Port) => ∀ l, l < n+1 → received p r l (xs l))
    intro r hr
    apply Spec.par (received p r)
    intro l hl
    have hp' := Mantissa.end_lane hp (s+2) (n*((n+1)*N))
    have hr' := Mantissa.end_lane hr (s+2+p*(n*((n+1)*N))) ((n+1)*N)
    have hl' := Mantissa.end_lane hl (s+2+p*(n*((n+1)*N))+r*((n+1)*N)) N
    apply (he p hp (column r l) _ (by omega)).map
    exact fun _ hx => hx.mono (by unfold endPos denseN; omega) (Nat.le_refl _)
  intro a h
  refine Spec.pure ⟨?_, fun p hp r hr => h p hp r hr 0 (Nat.succ_pos _),
    fun p hp r hr l hl => h p hp r hr (l+1) (Nat.succ_lt_succ hl)⟩
  intro p _
  rw [hz]
  exact hzero.mono (by omega) (Nat.le_refl _)

theorem denseN_poly {n N : Nat → Nat} (hn : Poly n) (hN : Poly N) :
    Poly (fun i => denseN (n i) (N i)) :=
  (Poly.const 2).add (hn.mul (hn.mul ((hn.add (Poly.const 1)).mul hN)))

#print axioms dense_size
#print axioms dense_out
#print axioms dense_spec
#print axioms denseN_poly

end CCV.MixedInvRoute
