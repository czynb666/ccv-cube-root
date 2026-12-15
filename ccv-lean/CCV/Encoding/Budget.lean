import CCV.Encoding.Depth

namespace CCV.Encoding

open Words

/-- Input layout: record bits, read-only inputs, one payload bit per reserved slot. -/
def payload (w n m p : Nat) : Expr := .var (n * stride w + m + p)

def rowPacket (w n m i : Nat) : List Expr :=
  [rowTest w n m i, cmpBit w i, loadBit w n m i,
   route w n m i 0 (payload w n m), route w n m i 1 (payload w n m)] ++
  (List.range (2*n)).map (predMask w n m i 0) ++
  (List.range (2*n)).map (predMask w n m i 1)

def packet (w n m s : Nat) : List Expr :=
  accept w n m s :: rejectBits w n m s (n * stride w) ::
    (List.range n).flatMap (rowPacket w n m)

theorem packet_length (w n m s : Nat) : (packet w n m s).length = n * (5 + 4*n) + 2 := by
  have aux (is : List Nat) : (is.flatMap (rowPacket w n m)).length = is.length * (5 + 4*n) := by
    induction is with
    | nil => simp
    | cons i is ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.length_cons,
        Nat.succ_mul is.length (5 + 4*n)]
      simp only [rowPacket, List.length_append, List.length_cons, List.length_nil,
        List.length_map, List.length_range]
      omega
  simp [packet, aux]

theorem depth_payload_route (w n m i u : Nat) :
    (route w n m i u (payload w n m)).depth ≤ 4 * height w n m + 8 := by
  have h := depth_route w m i u (n := n) (d := 0) (data := payload w n m)
    (fun _ _ => Nat.le_refl 0)
  omega

theorem rowPacket_depth {w n m i : Nat} (hi : i < n) :
    ∀ e ∈ rowPacket w n m i, e.depth ≤ 6 * height w n m + 15 := by
  intro e he
  have hr := depth_rowTest w m (Nat.le_of_lt hi)
  have hc := depth_cmpBit w n m i
  have hl := depth_loadBit w n m i
  have ha := depth_payload_route w n m i 0
  have hb := depth_payload_route w n m i 1
  simp only [rowPacket, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map] at he
  rcases he with ((rfl | rfl | rfl | rfl | rfl) | ⟨p, _, rfl⟩) | ⟨p, _, rfl⟩
  all_goals first | omega | exact Nat.le_trans (depth_predMask _ _ _ _ _ _) (by omega)

theorem packet_depth (w n m s : Nat) :
    ∀ e ∈ packet w n m s, e.depth ≤ 11 * height w n m + 17 := by
  intro e he
  simp only [packet, List.mem_cons, List.mem_flatMap, List.mem_range] at he
  rcases he with rfl | rfl | ⟨i, hi, he⟩
  · exact Nat.le.step (depth_accept w n m s)
  · exact depth_rejectBits _ _ _ _ _
  · exact Nat.le_trans (rowPacket_depth hi _ he) (by omega)

theorem nodes_of_packet_depth {e : Expr} {w n m : Nat}
    (h : e.depth ≤ 11 * height w n m + 17) : nodes e < (8 * scale w n m)^11 := by
  have hp : scale w n m ≠ 0 := by unfold scale; omega
  have hb : 2 ^ (height w n m + 2) ≤ 8 * scale w n m := by
    rw [height, Nat.pow_add, Nat.pow_succ]
    have := Nat.log2_self_le hp
    omega
  refine Nat.lt_of_lt_of_le (nodes_lt_pow_of_depth h) ?_
  calc
    _ ≤ 2 ^ ((height w n m + 2) * 11) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ _ := by rw [Nat.pow_mul]; exact Nat.pow_le_pow_left hb _

theorem sum_nodes_le {b : Nat} {es : List Expr} (h : ∀ e ∈ es, nodes e ≤ b) :
    (es.map nodes).sum ≤ es.length * b := by
  induction es with
  | nil => simp
  | cons e es ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm _ b]
    exact Nat.add_le_add (h e (by simp)) (ih fun a ha => h a (List.mem_cons_of_mem _ ha))

/-- No sharing credit, even for repeated parsing and repeated masks. -/
theorem packet_nodes (w n m s : Nat) :
    ((packet w n m s).map nodes).sum ≤ (n * (5 + 4*n) + 2) * (8 * scale w n m)^11 := by
  rw [← packet_length w n m s]
  exact sum_nodes_le (fun e he => Nat.le_of_lt (nodes_of_packet_depth (packet_depth w n m s e he)))

#print axioms packet_length
#print axioms packet_depth
#print axioms packet_nodes

end CCV.Encoding
