import CCV.MixedProbe.Base

namespace CCV.MixedProbe

open Words Sharing MixedInput Encoding.Extra.Mixed MixedSchedule

variable {m n N k d : Nat} {b : Data m n (k+1)} {ρ : Env}
    {g : Fin n → Fin 17 → Expr}

private def anyFin (f : Fin n → Expr) : Expr :=
  Encoding.anyTree n fun i => if hi : i < n then f ⟨i,hi⟩ else .lit false

private theorem anyFin_eval (f : Fin n → Expr) :
    (anyFin f).eval ρ = true ↔ ∃ i, (f i).eval ρ = true := by
  rw [anyFin, Encoding.eval_anyTree]
  constructor
  · rintro ⟨i, hi, hv⟩
    rw [dite_eq_left hi] at hv
    exact ⟨_, hv⟩
  · rintro ⟨i, hv⟩
    exact ⟨i.val, i.isLt, by rw [dite_eq_left i.isLt]; exact hv⟩

private theorem anyFin_depth {f : Fin n → Expr} {t : Nat} (hn : n ≤ 2^t)
    (hf : ∀ i, (f i).depth ≤ d) : (anyFin f).depth ≤ d + t := by
  apply Encoding.depth_anyTree_of_le hn
  intro i hi
  rw [dite_eq_left hi]
  exact hf _

/-- Only the boot address reads the isolated tape. The local probes may also read
    panel wires. Vacant slots can share an address with a real row, so mask by `v`. -/
private def changes (m N : Nat) (i : Fin (pad n)) (v : Bool)
    (g : Fin n → Fin 17 → Expr) : Expr :=
  anyFin fun r : Fin n => anyFin fun j : Fin 17 =>
    .and (isolate m n N (Boot.addressExpr m N i r j)) (.xor (.lit v) (g r j))

def route (m n N i : Nat) (v : Bool) (g : Fin n → Fin 17 → Expr) : Expr :=
  if hi : i < pad n then .xor (.lit v) (changes m N ⟨i,hi⟩ v g) else .lit v

theorem route_eval (h : Connected b ρ) (hb : ok b = true) (i : Nat) (f : Test k)
    (hg : ∀ r j, (g r j).eval ρ = f (chunk b r)[j.val]?) :
    (route m n (k+1) i (f none) g).eval ρ = f (assembled b)[i]? := by
  obtain ⟨hr, hn, hw⟩ := accepted hb
  have hl : (assembled b).length = (boot hn b).length := by
    rw [assembled_eq hr hw, Lift.Mixed.row_count, boot, Congruence.Boot.table_length]
  by_cases hi : i < pad n
  · have hx : (changes m (k+1) ⟨i,hi⟩ (f none) g).eval ρ =
        (f none ^^ f (assembled b)[i]?) := by
      apply Bool.eq_iff_iff.mpr
      simp only [changes, anyFin_eval, Expr.eval, Bool.and_eq_true, h.raw.eval_isolate,
        Boot.address_eval hb, Boot.hit_iff hb, hg]
      constructor
      · rintro ⟨r, j, he, hv⟩
        by_cases hj : j.val < (chunk b r).length
        · rwa [← he, Boot.base, chunk_at hb r hj]
        simp [List.getElem?_eq_none (Nat.le_of_not_gt hj)] at hv
      · intro hv
        by_cases hj : i < (assembled b).length
        · rw [hl] at hj
          obtain ⟨r, j, he, hj⟩ := Boot.cover hn hb hj
          rw [Boot.block_length] at hj
          refine ⟨r, j, he, ?_⟩
          rwa [← he, Boot.base, chunk_at hb r hj] at hv
        simp [List.getElem?_eq_none (Nat.le_of_not_gt hj)] at hv
    rw [route, dite_eq_left hi, Expr.eval, Expr.eval, hx]
    simp
  · have hout : (assembled b).length ≤ i := by
      rw [hl]
      exact Nat.le_trans (Boot.boot_bound hn b)
        (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_of_not_gt hi))
    rw [route, dite_eq_right hi, Expr.eval, List.getElem?_eq_none hout]

theorem route_depth {i : Nat} {v : Bool} (hg : ∀ r j, (g r j).depth ≤ d) :
    (route m n N i v g).depth ≤ d + short m n N + size m n N + 12 := by
  have hn : n ≤ 2^size m n N := by have := (size_bounds m n N).1; omega
  rw [route]
  split
  next hi =>
    have hc : (changes m N ⟨i,hi⟩ v g).depth ≤ d + short m n N + 7 + size m n N := by
      apply anyFin_depth hn
      intro r
      apply anyFin_depth (d := d + short m n N + 2) (t := 5) (by decide)
      intro j
      have := hg r j
      have := start_depth m n N r.val (i-j.val)
      simp only [Expr.depth, depth_isolate, Boot.addressExpr]
      omega
    rw [Expr.depth, Expr.depth]
    omega
  next => exact Nat.zero_le _

#print axioms route_eval
#print axioms route_depth

end CCV.MixedProbe
