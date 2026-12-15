import CCV.MuxCursor.Linked

namespace CCV.MuxCursor.Linked
open Replay Sharing SeriesDag IndexExpr TreeCursor
open CCV.IndexExpr.Shape (dim)

variable {src : Bus} {M d b h : Nat} {g : Gate}

private def Contains (src : Bus) (h b : Nat) (e : Words.Expr) (g : Gate) :=
  ∃ j, j < slots h ∧ slot src h e b j = g

/-- A leaf gate that occurs for every adequate leaf allocation also occurs
    in the whole OR tree. The allocation depth need not be minimal. -/
private theorem under_or {f : Nat → Words.Expr} (hd : d < M)
    (dep : (Fold.tree false M f).depth ≤ h)
    (leaf : ∀ k a, (f d).depth ≤ k → Contains src k a (f d) g) :
    Contains src h b (Fold.tree false M f) g := by
  induction M using Nat.strongRecOn generalizing f d h b with
  | ind M ih =>
    by_cases single : M = 1
    · subst M
      have : d = 0 := by omega
      subst d
      rw [Fold.tree_one] at dep ⊢
      exact leaf h b dep
    have split : Fold.tree false M f = .or (Fold.tree false (M/2) f)
        (Fold.tree false (M-M/2) fun i => f (M/2+i)) := Fold.tree_split false f (by omega)
    rw [split, Words.Expr.depth] at dep
    cases h with
    | zero => omega
    | succ h =>
      obtain ⟨dl, dr⟩ := Nat.max_le.mp (Nat.le_of_succ_le_succ dep)
      rw [split]
      have size := slots_step h
      by_cases left : d < M/2
      · obtain ⟨j, hj, he⟩ := ih (M/2) (by omega) (b := b) left dl leaf
        exact ⟨j, by omega, by rw [slot, nodeGate, ite_eq_left hj, he]⟩
      · have go := ih (M-M/2) (by omega) (d := d-M/2) (b := b+slots h) (by omega) dr
        obtain ⟨j, hj, he⟩ := go (by rwa [Nat.add_sub_of_le (Nat.le_of_not_lt left)])
        refine ⟨slots h+j, by omega, ?_⟩
        rw [slot, nodeGate, ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left, he]

private theorem copy {e : Words.Expr} {u : Nat} (dep : (e.and (.var u)).depth ≤ h) :
    Contains src h b (e.and (.var u)) (.bin .and (src u) (src u)) := by
  cases h with
  | zero => rw [Words.Expr.depth] at dep; omega
  | succ h =>
    have := slots_pos h
    have := slots_step h
    refine ⟨slots h + (slots h-1), by omega, ?_⟩
    rw [slot, nodeGate, ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left,
      slot, padGate, ite_eq_left rfl]

private theorem in_right (src : Bus) (b : Nat) (hd : d < M) :
    let v := src (1+Series.rounds M+d)
    ∃ j, j < Encoded.muxN M ∧ ¬ Mux.Outer (Encoded.muxN M) j ∧
      slot src (Encoded.muxHeight M) (Encoded.muxExpr M) b j = .bin .and v v := by
  intro v
  have dep := Encoded.mux_depth M
  unfold Encoded.muxN
  cases eq : Encoded.muxHeight M with
  | zero => rw [eq, Encoded.muxExpr, Words.Expr.depth] at dep; omega
  | succ h =>
    rw [eq, Encoded.muxExpr, Words.Expr.depth] at dep
    have dr : (Fold.tree false M (Plan.term M)).depth ≤ h :=
      (Nat.max_le.mp (Nat.le_of_succ_le_succ dep)).2
    obtain ⟨u, hu, he⟩ := under_or (src := src) (b := b+slots h) (g := .bin .and v v) hd dr
      (fun _ _ hfit => copy hfit)
    have size := slots_step h
    refine ⟨slots h+u, by omega, by unfold Mux.Outer; omega, ?_⟩
    rw [Encoded.muxExpr, slot, nodeGate, ite_eq_right (by omega), ite_eq_left (by omega),
      Nat.add_sub_cancel_left]
    exact he

/-- Every real test result has a consumer in the previously uncovered
    right subtree of *each* output lane. Both gate records are generated. -/
theorem data_pair {S : IndexExpr.Shape} {z p : Nat} (hp : p < 2*dim S.n z) (hd : d < 11*dim S.n z) :
    let a := program S
    let v := Roots.pin S z d
    ∃ j, j < Graph.size S z ∧ ¬ Mux.Outer (Graph.size S z) j ∧
      (S.family z).gate (Graph.idAt S z p j) = .bin .and v v ∧
      GateRuns a.gen (parameter z) (a.width z) (a.space z) (Graph.idAt S z p j) (.bin .and v v) ∧
      GateRuns a.gen (parameter z) (a.width z) (a.space z) v (Tap.answer (Roots.stride S z) v) := by
  intro a v
  obtain ⟨j,hj,hr,he⟩ := in_right (Graph.wire S z p) (Graph.first S z + p * Graph.size S z) hd
  have ev : Graph.wire S z p (1+Series.rounds (11*dim S.n z)+d) = v := by
    rw [Graph.wire, Encoded.muxWire, ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _)),
      Nat.add_sub_cancel_left, ite_eq_left hd]; rfl
  rw [ev] at he
  have hg : (S.family z).gate (Graph.idAt S z p j) = .bin .and v v :=
    (Lane.block_gate (dim S.w z) (dim S.m z) (dim S.cap z) hp hj).trans he
  refine ⟨j, hj, hr, hg, ?_, (data_runs (S := S) (z := z) hd).2.2⟩
  rw [← hg]
  exact mux_runs (S := S) (z := z) hp hj

#print axioms data_pair

end CCV.MuxCursor.Linked
