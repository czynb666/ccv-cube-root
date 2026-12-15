import CCV.MixedSchedule.BootSize

namespace CCV.MixedSchedule.Boot

open Spin Lift Lift.Mixed Model
open Spin.Coordinates (encode arithmetic)
open Congruence (tensorRep)

variable {a b t : Nat} (hn : 3 ≤ a+1)

private def unitPort (_ : Nat) : Option (Coordinates.Data a) := some (encode (scalar 1))

private def Stored (b : Nat) (v : Option (Coordinates.Data a)) :=
  ∃ A : Mat (a+1), v = some (encode A) ∧ Bounded b A

/-- The postorder invariant includes proper subexpressions, not just the root. -/
private structure Rated (b : Nat) (e : Expr (lang (a+1))) (A : Mat (a+1)) : Prop where
  value : e.eval (arithmetic hn 1) unitPort = some (encode A)
  center : Centered A
  rows : ∀ v ∈ Congruence.post (arithmetic hn 1) unitPort e, Stored b v

variable {hn} {A B : Mat (a+1)} {e f : Expr (lang (a+1))}

private theorem Rated.port (p : Nat) : Rated hn b (.port p) (scalar 1) :=
  ⟨rfl, centered_scalar _, by simp [Congruence.post]⟩

private theorem Rated.src (s : Source) (h : Bounded b ((alg (model hn) (scalar 1)).src s)) :
    Rated hn b (.src s) ((alg (model hn) (scalar 1)).src s) := by
  refine ⟨rfl, Coordinates.src_centered hn 1 s, ?_⟩
  intro v hv
  obtain rfl := List.mem_singleton.mp hv
  exact ⟨_, rfl, h⟩

private theorem Rated.un (o : Unary (a+1)) (x : Rated hn b e A)
    (h : Bounded b ((alg (model hn) (scalar 1)).un o A)) :
    Rated hn b (.un o e) ((alg (model hn) (scalar 1)).un o A) := by
  have ev : (Expr.un o e).eval (arithmetic hn 1) unitPort =
      some (encode ((alg (model hn) (scalar 1)).un o A)) := by
    change (e.eval (arithmetic hn 1) unitPort).map ((arithmetic hn 1).un o) = _
    rw [x.value, Option.map_some]
    change some (encode ((alg (model hn) (scalar 1)).un o (Coordinates.decode (encode A)))) = _
    rw [Coordinates.recover x.center]
  have hc := Coordinates.un_centered hn 1 o (encode A)
  rw [Coordinates.recover x.center] at hc
  refine ⟨ev, hc, ?_⟩
  intro v hv
  change v ∈ Congruence.post (arithmetic hn 1) unitPort e ++
    [(Expr.un o e).eval (arithmetic hn 1) unitPort] at hv
  rw [List.mem_append, List.mem_singleton] at hv
  rcases hv with hv | rfl
  · exact x.rows _ hv
  · exact ⟨_, ev, h⟩

private theorem Rated.bin (o : Binary (a+1)) (x : Rated hn b e A) (y : Rated hn b f B)
    (h : Bounded b ((alg (model hn) (scalar 1)).bin o A B)) :
    Rated hn b (.bin o e f) ((alg (model hn) (scalar 1)).bin o A B) := by
  have ev : (Expr.bin o e f).eval (arithmetic hn 1) unitPort =
      some (encode ((alg (model hn) (scalar 1)).bin o A B)) := by
    change (e.eval (arithmetic hn 1) unitPort).bind (fun z =>
      (f.eval (arithmetic hn 1) unitPort).map ((arithmetic hn 1).bin o z)) = _
    rw [x.value, Option.bind_some, y.value, Option.map_some]
    change some (encode ((alg (model hn) (scalar 1)).bin o
      (Coordinates.decode (encode A)) (Coordinates.decode (encode B)))) = _
    rw [Coordinates.recover x.center, Coordinates.recover y.center]
  have hc := Coordinates.bin_centered hn 1 o (encode A) (encode B)
  rw [Coordinates.recover x.center, Coordinates.recover y.center] at hc
  refine ⟨ev, hc, ?_⟩
  intro v hv
  change v ∈ Congruence.post (arithmetic hn 1) unitPort e ++
    Congruence.post (arithmetic hn 1) unitPort f ++ [(Expr.bin o e f).eval (arithmetic hn 1) unitPort] at hv
  rw [List.mem_append, List.mem_append, List.mem_singleton] at hv
  rcases hv with (hv | hv) | rfl
  · exact x.rows _ hv
  · exact y.rows _ hv
  · exact ⟨_, ev, h⟩

private theorem at_one (ha : A = scalar 1) (mk : Bounded b A → Rated hn b e A) :
    Rated hn b e (scalar 1) := by
  subst A; exact mk (.scalar (Short.one b))

private theorem low : Rated hn b (.src .low) (scalar 1) :=
  at_one inv_one (fun h => .src .low h)

variable (hn)

private theorem seeded (v : Val (a+1)) : Rated hn b (seed v) (scalar 1) := by
  have he : (alg (model hn) (scalar 1)).bin (.seed v) (scalar 1) (scalar 1) = scalar 1 := by
    let S := (model hn).proj v
    change add (scl 1 S) (scl 1 (sub (scalar 1) S)) = _
    rw [scl_one, scl_one, Spin.Mixed.add_compl]
  exact at_one he fun h => .bin (.seed v) (.src .high (.scalar (Short.one _))) low h

private theorem relabeled (f : Fin (a+1) → Fin (a+1)) (p : Nat) :
    Rated hn b (.un (.lin (.perm f)) (.port p)) (scalar 1) := by
  have he : relabel f (scalar 1) = scalar 1 := by
    refine Mat.ext rfl ?_
    intro i
    simp [relabel, scalar, Four.push, Four.spike, Four.sum_const]
  exact at_one he fun h => .un (.lin (.perm f)) (.port p) h

/-- A push of the zero vector is zero even for a non-injective dummy table. -/
theorem perm_chunk (f : Fin (a+1) → Fin (a+1)) (p : Nat) :
    Congruence.Boot.chunk hn (.perm f p) = [some (encode (scalar 1))] :=
  congrArg (fun v => [v]) (relabeled (b := 0) hn f p).value

private theorem raw_expr (ht : a+1 ≤ 2^t) (s : Form (a+1)) (p q : Nat) :
    Rated hn (4*t+11) (rawExpr s p q) (Spin.Mixed.rawUnit s) := by
  have root := (bound_raw ht s).mono (show 2*t+5 ≤ 4*t+11 by omega)
  rw [← Spin.Mixed.raw_unit (tensorRep hn) (by omega) s] at root ⊢
  have ip (k : Nat) : Rated hn (4*t+11) (.un .inv (.port k)) (inv (scalar 1)) := by
    refine .un .inv (.port k) ?_
    change Bounded _ (inv (scalar 1))
    rw [inv_one]; exact .scalar (Short.one _)
  cases s with
  | neg => exact ip p
  | dual => exact .un (.lin .dual) (ip p) root
  | meet =>
    refine .un .inv (.bin .add (ip p) (ip q) ?_) root
    change Bounded _ (add (inv (scalar 1)) (inv (scalar 1)))
    rw [inv_one, add_scalar]
    exact (bound_raw ht .join).mono (by omega)
  | join => exact .bin .add (.port p) (.port q) root
  | pack i j => exact .bin (.pack i j) (.port p) (.port q) root
  | splitP i =>
    refine .un .inv (.un (.lin (.ellP i)) (ip p) ?_) root
    change Bounded _ (scalar (ellP i (inv (scalar 1))))
    rw [inv_one, ellP_scalar]; exact .scalar (Short.one _)
  | splitQ i => exact .un (.lin (.scaledQ i)) (.port p) root

private theorem corrected (ht : a+1 ≤ 2^t) (s : Form (a+1)) (p q : Nat) :
    Rated hn (4*t+11) (out s p q) (scalar 1) := by
  let A := Spin.Mixed.rawUnit s
  have hs : Rated hn (4*t+11) (.bin .add (rawExpr s p q) (.src .low)) (add A (scalar 1)) :=
    .bin .add (raw_expr hn ht s p q) low ((bound_shift ht s).mono (by omega))
  have he : (alg (model hn) (scalar 1)).bin (.addLc s) (inv (add A (scalar 1))) (scalar 1) =
      scalar 1 := by
    change add (inv (add A (scalar 1))) (scl 1 ((ops (tensorRep hn)).lc s)) = scalar 1
    rw [scl_one, Spin.Mixed.lc_eq _ (by omega)]
    exact Spin.Mixed.add_compl _
  refine at_one inv_one fun h => .un .inv ?_ h
  exact at_one he fun h => .bin (.addLc s) (.un .inv hs (bound_shift_inv (by omega) ht s)) low h

private def fits (hn : 3 ≤ a+1) (b : Nat) : Option (Expr (lang (a+1))) → Prop
  | none => True
  | some e => Rated hn b e (scalar 1)

private theorem emits (ht : a+1 ≤ 2^t) (g : Gate (a+1)) :
    let z := emit (fun _ => false) g
    fits hn (4*t+11) z.1 ∧ fits hn (4*t+11) z.2 := by
  cases g with
  | pad | drop _ => exact ⟨trivial, trivial⟩
  | copy p => exact ⟨Rated.port p, trivial⟩
  | input _ => exact ⟨seeded hn (.bit false), trivial⟩
  | const b => exact ⟨seeded hn (.bit b), trivial⟩
  | load v => exact ⟨seeded hn (.plane v), trivial⟩
  | perm f p => exact ⟨relabeled hn f p, trivial⟩
  | neg p => exact ⟨corrected hn ht .neg p p, trivial⟩
  | dual p => exact ⟨corrected hn ht .dual p p, trivial⟩
  | cmp p q | meetJoin p q => exact ⟨corrected hn ht .meet p q, corrected hn ht .join p q⟩
  | pack i j p q => exact ⟨corrected hn ht (.pack i j) p q, trivial⟩
  | split i p => exact ⟨corrected hn ht (.splitP i) p p, corrected hn ht (.splitQ i) p p⟩

private theorem stored (ht : a+1 ≤ 2^t) (g : Gate (a+1)) :
    ∀ v ∈ Congruence.Boot.chunk hn g, Stored (4*t+11) v := by
  have part (q : Option (Expr (lang (a+1)))) (h : fits hn (4*t+11) q) :
      ∀ v ∈ q.elim [] (Congruence.post (arithmetic hn 1) unitPort), Stored (4*t+11) v := by
    cases q with
    | none => simp
    | some e => exact (show Rated hn (4*t+11) e (scalar 1) from h).rows
  obtain ⟨hl, hr⟩ := emits hn ht g
  intro v hv
  exact (List.mem_append.mp hv).elim (part _ hl v) (part _ hr v)

/-- Logarithmic integer lengths for all pre-rounding coordinates of all templates. -/
theorem chunk_short (ht : a+1 ≤ 2^t) (g : Gate (a+1)) (j : Nat) (c : Fin (a+1)) :
    Short (4*t+11) (raw (Congruence.Boot.chunk hn g)[j]?.join c) := by
  cases he : (Congruence.Boot.chunk hn g)[j]? with
  | none => cases c using Fin.cases <;> exact Short.zero _
  | some v =>
    obtain ⟨A, rfl, hb⟩ := stored hn ht g v (List.mem_of_getElem? he)
    cases c using Fin.cases with
    | zero => exact hb.a
    | succ i => exact hb.z i.castSucc

theorem chunk_width (P : Nat) (g : Gate (a+1)) (j : Nat) (c : Fin (a+1)) :
    let q := raw (Congruence.Boot.chunk hn g)[j]?.join c
    q.num.natAbs < 2^width P (a+1) ∧ q.den < 2^width P (a+1) := by
  have ht : a+1 ≤ 2^ell P (a+1) :=
    Nat.le_trans (by omega : a+1 ≤ coords P (a+1) + (a+1) + stages P + 8) (Series.rounds_cover _)
  have h := chunk_short hn ht g j c
  have hw : 2^(4*ell P (a+1)+11) < 2^width P (a+1) :=
    Nat.pow_lt_pow_right (by decide) (by unfold width bits; omega)
  exact ⟨Nat.lt_of_le_of_lt h.1 hw, Nat.lt_of_le_of_lt h.2 hw⟩

#print axioms perm_chunk
#print axioms chunk_short
#print axioms chunk_width

end CCV.MixedSchedule.Boot
