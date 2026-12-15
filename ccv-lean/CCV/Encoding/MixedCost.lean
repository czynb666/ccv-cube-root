import CCV.Encoding.MixedShape
import CCV.Encoding.Budget

namespace CCV.Encoding.Extra.Mixed

open Model Words

variable {m n N : Nat} {ds : Rows n N} {b : Data m n N}

theorem depth_zeroImages (m n N i : Nat) :
    (zeroImages m n N i).depth ≤ 2 * size m n N + 1 := by
  have hh := (size_bounds m n N).1
  unfold zeroImages
  refine Nat.le_trans (depth_allFin (show N ≤ 2^size m n N by omega)
    (fun a => depth_fieldEq m (size m n N) (colImage N i a) 0)) ?_
  omega

theorem depth_permImages (m n N i : Nat) :
    (permImages m n N i).depth ≤ 5 * size m n N + 5 := by
  let k := size m n N
  have hh := (size_bounds m n N).1
  have hn : N ≤ 2^k := by unfold k; omega
  simp only [permImages]
  refine Nat.le_trans (depth_allFin hn (d := 4*k+5) ?_) (by unfold k; omega)
  intro a
  refine Nat.le_trans (depth_mux (d := 2*k+3) _ _ _ ?_) (by omega)
  intro u
  rw [Expr.depth]
  apply Nat.succ_le_succ
  refine Nat.max_le.mpr ⟨Nat.zero_le _, ?_⟩
  refine Nat.le_trans (depth_allFin hn (d := k+2) ?_) (by omega)
  intro c
  split
  · exact Nat.zero_le _
  · exact Nat.succ_le_succ (depth_fieldEq _ _ _ _)

theorem depth_goodRow (m n N i : Nat) :
    (goodRow m n N i).depth ≤ 15 * size m n N + 16 := by
  unfold goodRow
  refine Nat.le_trans (depth_header (d := 5 * size m n N + 6) _ _ _ ?_) (by omega)
  intro r
  have := depth_permImages m n N i
  have := depth_zeroImages m n N i
  split <;> simp only [Expr.depth] <;> omega

theorem depth_lineRow (m n N i : Nat) :
    (lineRow m n N i).depth ≤ 21 * size m n N + 21 := by
  let k := size m n N
  have hh := (size_bounds m n N).1
  have hn : n ≤ 2^k := by unfold k; omega
  unfold lineRow
  refine Nat.le_trans (depth_header (d := 11*k+11) _ _ _ ?_) (by unfold k; omega)
  intro r
  rw [Expr.depth]
  apply Nat.succ_le_succ
  refine Nat.max_le.mpr ⟨Nat.zero_le _, ?_⟩
  refine Nat.le_trans (depth_allFin hn (d := 10*k+10) ?_) (by omega)
  intro j
  split
  · exact Nat.le_trans (depth_header (d := 0) _ _ _ (fun _ => Nat.le_refl 0))
      (Nat.le_of_eq (Nat.zero_add _))
  · exact Nat.zero_le _

theorem depth_shapeTest (m n N : Nat) :
    (shapeTest m n N).depth ≤ 22 * size m n N + 22 := by
  have hh := (size_bounds m n N).1
  have hn : n ≤ 2^size m n N := by omega
  have := depth_allFin hn (fun i => depth_goodRow m n N i.val)
  have := depth_allFin hn (fun i => depth_lineRow m n N i.val)
  simp only [shapeTest, syntaxTest, Expr.depth]
  omega

def relay (m n N i u : Nat) (data : Nat → Expr) : Expr :=
  anyTree (2*n) fun p => .and (wire m n N i u p) (data p)

theorem eval_relay (h : decode b = some ds) {i : Fin n} {u p : Nat}
    (he : (ds i).refs[u]? = some p) (data : Nat → Expr) :
    (relay m n N i.val u data).eval b.env = (data p).eval b.env := by
  obtain ⟨hr, _, ht⟩ := decode_iff.mp h
  have hp := (covered_of_typed (fun i => (hr i).2) ht i).2 p (List.mem_iff_getElem?.mpr ⟨u,he⟩)
  apply Bool.eq_iff_iff.mpr
  simp only [relay, eval_anyTree, Expr.eval, Bool.and_eq_true, hr.eval_wire i, he,
    Option.some.injEq]
  exact ⟨fun ⟨_, _, eq, hv⟩ => eq.symm ▸ hv, fun hv => ⟨p, hp, rfl, hv⟩⟩

theorem depth_relay (m n N i u : Nat) {data : Nat → Expr} {d : Nat}
    (hd : ∀ p, p < 2*n → (data p).depth ≤ d) :
    (relay m n N i u data).depth ≤ max (10*size m n N + 10) d + size m n N + 1 := by
  have hh := (size_bounds m n N).1
  rw [Nat.add_right_comm]
  apply depth_anyTree_of_le (show 2*n ≤ 2^size m n N by omega)
  intro p hp
  have := depth_wire m n N i u p
  have := hd p hp
  rw [Expr.depth]
  omega

def lines (m n N i : Nat) : List Expr :=
  [goodRow m n N i, lineRow m n N i] ++
    (List.range (2*n)).map (wire m n N i 0) ++ (List.range (2*n)).map (wire m n N i 1)

def signals (m n N : Nat) : List Expr :=
  shapeTest m n N :: (List.range n).flatMap (lines m n N)

theorem signals_length (m n N : Nat) : (signals m n N).length = n*(2+4*n)+1 := by
  have aux (is : List Nat) : (is.flatMap (lines m n N)).length = is.length * (2 + 4*n) := by
    induction is with
    | nil => simp
    | cons i is ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.length_cons,
        Nat.succ_mul is.length (2 + 4*n)]
      simp only [lines, List.length_append, List.length_cons, List.length_nil,
        List.length_map, List.length_range]
      omega
  simp [signals, aux]

theorem signals_depth (m n N : Nat) :
    ∀ e ∈ signals m n N, e.depth ≤ 22 * size m n N + 22 := by
  intro e he
  simp only [signals, List.mem_cons, List.mem_flatMap, lines, List.mem_append, List.mem_map,
    List.not_mem_nil, or_false] at he
  rcases he with rfl | ⟨i, _, ((rfl | rfl) | ⟨p, _, rfl⟩) | ⟨p, _, rfl⟩⟩
  · exact depth_shapeTest _ _ _
  · exact Nat.le_trans (depth_goodRow _ _ _ _) (by omega)
  · exact Nat.le_trans (depth_lineRow _ _ _ _) (by omega)
  · exact Nat.le_trans (depth_wire _ _ _ _ _ _) (by omega)
  · exact Nat.le_trans (depth_wire _ _ _ _ _ _) (by omega)

theorem slots_bound (m n N : Nat) :
    2 ^ (22 * size m n N + 23) ≤ (8 * (15 + m + 2*n + N)) ^ 22 := by
  have hb : 2 ^ (size m n N + 2) ≤ 8 * (15 + m + 2*n + N) := by
    rw [Nat.pow_add]
    have := (size_bounds m n N).2
    omega
  calc
    _ ≤ 2 ^ ((size m n N + 2) * 22) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ _ := by rw [Nat.pow_mul]; exact Nat.pow_le_pow_left hb _

theorem signals_nodes (m n N : Nat) : ((signals m n N).map nodes).sum ≤
    (n*(2+4*n)+1) * (8 * (15 + m + 2*n + N)) ^ 22 := by
  rw [← signals_length m n N]
  exact sum_nodes_le (fun e he => Nat.le_trans
    (Nat.le_of_lt (nodes_lt_pow_of_depth (signals_depth m n N e he))) (slots_bound m n N))

#print axioms eval_relay
#print axioms depth_relay
#print axioms signals_depth
#print axioms signals_nodes

end CCV.Encoding.Extra.Mixed
