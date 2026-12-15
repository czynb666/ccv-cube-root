import CCV.TreeCursor.Original

namespace CCV.TreeCursor.Shape
open Registers Replay Sharing IndexExpr

private def bandCode (n h t p : Expr 1) : Expr 1 :=
  .iteLt t 1 0 <| .iteLt t (h+1) 1 <| .iteLt t (h+2) 0 <|
    .iteLt p (11*n) 0 (.iteLt p (11*n+2*n) 1 0)

private theorem bandCode_iff (n h t p : Expr 1) (z i : Nat)
    (ht : t.eval z (arg i) < h.eval z (arg i) + 3) :
    let N := n.eval z (arg i)
    let H := h.eval z (arg i)
    let T := t.eval z (arg i)
    let P := p.eval z (arg i)
    0 < (bandCode n h t p).eval z (arg i) ↔
      (0 < T ∧ T ≤ H) ∨ (T = H + 2 ∧ 11*N ≤ P ∧ P < 11*N + 2*N) := by
  intro N H T P
  change T < H + 3 at ht
  change 0 < (if T < 1 then 0 else if T < H+1 then 1 else if T < H+2 then 0 else
    if P < 11*N then 0 else if P < 11*N+2*N then 1 else 0) ↔ _
  split
  · omega
  split
  · omega
  split
  · omega
  split
  · omega
  split <;> omega

variable (s : Shape)

def bands := bandCode s.n.wk (Rows.height s.w.wk s.n.wk s.m.wk) s.layer s.row

/-- Check the end of the table as well: a caller may have appended a suffix. -/
def owns : Expr 1 := .iteLt .idNo s.volume.wk (.iteLt .idNo s.prefixLen 1 s.bands) 0

def attach (rest : Patch) : Patch := Patch.select 0 s.owns s.route rest

variable {s} {z i t u j : Nat}

private theorem At.in_band (a : s.At z i t u j) (ht : t < s.H z + 3) :
    0 < s.bands.eval z (arg i) ↔ s.Band z t (u / RowLayout.pitch (s.N z)) := by
  have he : (Rows.height s.w.wk s.n.wk s.m.wk).eval z (arg i) = s.H z := by
    rw [Rows.eval_height, eval_closed, eval_closed, eval_closed]; rfl
  have h := bandCode_iff s.n.wk (Rows.height s.w.wk s.n.wk s.m.wk) s.layer s.row z i
    (by rwa [he, a.fields.1])
  dsimp only at h
  rw [he, a.fields.1, a.coords.1, eval_closed] at h
  exact h

theorem owns_iff (s : Shape) (z i : Nat) : 0 < s.owns.eval z (arg i) ↔ s.Known z i := by
  change 0 < (if i < s.volume.wk.eval z (arg i) then
    if i < s.prefixLen.eval z (arg i) then 1 else s.bands.eval z (arg i) else 0) ↔ _
  rw [eval_closed, eval_volume, eval_prefix]
  constructor
  · split
    · rename_i hi
      split
      · next hp => exact fun _ => .inl hp
      · next hp =>
        obtain ⟨t, u, j, a, ht⟩ := unpack (Nat.le_of_not_lt hp) hi
        exact fun h => .inr ⟨t, u, j, a, (a.in_band ht).mp h⟩
    · omega
  · intro h
    rw [ite_eq_left h.lt]
    rcases h with hp | ⟨t, u, j, a, hb⟩
    · rw [ite_eq_left hp]; exact Nat.zero_lt_one
    · rw [ite_eq_right (Nat.not_lt.mpr a.internal)]
      exact (a.in_band (by unfold Band at hb; omega)).mpr hb

theorem attach_matches {rest : Patch} {g : Gate} (op : rest.conj = false)
    (known : s.Known z i → s.route.Matches z i g)
    (other : ¬ s.Known z i → rest.Matches z i g) : (s.attach rest).Matches z i g := by
  apply Patch.select_matches (p := s.route) (q := rest) op.symm
  split
  · next h => exact known ((s.owns_iff z i).mp h)
  · next h => exact other (fun e => h ((s.owns_iff z i).mpr e))

/-- Conditional only on an expression description for the complement, not
    on a generator for any part. The original cap is not given to the machine. -/
theorem original_uniform (s : Shape) (cap : Nat → Nat) (rest : Patch) (op : rest.conj = false)
    (other : ∀ z i, i < (s.original z (cap z)).size → ¬ s.Known z i →
      rest.Matches z i ((s.original z (cap z)).gate i)) :
    let p := s.attach rest
    LogUniform p.gen (fun z => s.original z (cap z)) (p.exponent s.power) (p.budget s.power) := by
  exact (s.attach rest).uniform s.power (fun z => Nat.le_of_lt (s.size z)) s.inputs
    (fun z i hi => attach_matches op (fun h => h.matches _) (other z i hi))

#print axioms owns_iff
#print axioms attach_matches
#print axioms original_uniform

end CCV.TreeCursor.Shape
