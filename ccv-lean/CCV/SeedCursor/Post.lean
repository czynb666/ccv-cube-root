import CCV.SeedCursor.Cells

namespace CCV.SeedCursor

open Spin Model Lift
open Lift.Mixed hiding rows
open Spin.Coordinates (encode decode arithmetic)
open Congruence (post tensorRep)

variable {a : Nat} (hn : 3 ≤ a+1)

private def coordPort (_ : Nat) : Option (Coordinates.Data a) := some (encode (scalar 1))
private def matPort (_ : Nat) : Option (Mat (a+1)) := some (scalar 1)
private abbrev matAlg := alg (model hn) (scalar 1)

private theorem decode_eval (e : Expr (lang (a+1))) :
    (e.eval (arithmetic hn 1) coordPort).map decode = e.eval (matAlg hn) matPort := by
  induction e with
  | port p => exact congrArg some (Coordinates.recover (centered_scalar 1))
  | src s => exact congrArg some (Coordinates.recover (Coordinates.src_centered hn 1 s))
  | un o e ih =>
    rw [Expr.eval, Expr.eval, ← ih]
    cases e.eval (arithmetic hn 1) coordPort with
    | none => rfl
    | some u => exact congrArg some (Coordinates.recover (Coordinates.un_centered hn 1 o u))
  | bin o e f he hf =>
    rw [Expr.eval, Expr.eval, ← he, ← hf]
    cases e.eval (arithmetic hn 1) coordPort with
    | none => rfl
    | some u =>
      cases f.eval (arithmetic hn 1) coordPort with
      | none => rfl
      | some v => exact congrArg some (Coordinates.recover (Coordinates.bin_centered hn 1 o u v))

/-- The coordinate evaluation encodes every entry, including all proper subtrees. -/
private theorem post_encode (e : Expr (lang (a+1))) :
    post (arithmetic hn 1) coordPort e = (post (matAlg hn) matPort e).map (Option.map encode) := by
  have ev (t : Expr (lang (a+1))) : t.eval (arithmetic hn 1) coordPort =
      (t.eval (matAlg hn) matPort).map encode := by
    rw [← decode_eval hn t]
    cases t.eval (arithmetic hn 1) coordPort with
    | none => rfl
    | some u => exact congrArg some (Coordinates.encode_decode u).symm
  induction e with
  | port | src => rfl
  | un o e ih => rw [post, post, ih, ev, List.map_append]; rfl
  | bin o e f he hf => rw [post, post, he, hf, ev, List.map_append, List.map_append]; rfl

private theorem seed_post (v : Val (a+1)) :
    post (matAlg hn) matPort (seed v) = [some (scalar 1), some (scalar 1), some (scalar 1)] := by
  have h : (seed v).eval (matAlg hn) matPort = some (scalar 1) :=
    seed_unit (Spin.Mixed.unit_laws (tensorRep hn)) matPort v
  change [some (scalar 1), some (inv (scalar 1)), (seed v).eval (matAlg hn) matPort] = _
  rw [h, inv_one]

private theorem raw_eval (f : Form (a+1)) (p q : Nat) :
    (rawExpr f p q).eval (matAlg hn) matPort = some (Spin.Mixed.rawUnit f) := by
  rw [← Spin.Mixed.raw_unit (tensorRep hn) (by omega) f]
  cases f <;> rfl

private theorem raw_post (f : Form (a+1)) (p q : Nat) :
    post (matAlg hn) matPort (rawExpr f p q) = (rawRows f).map (fun u => some u.mat) := by
  have h := raw_eval hn f p q
  cases f with
  | neg | join | pack | splitQ => exact congrArg (fun z => [z]) h
  | dual =>
    change [some (inv (scalar 1)), (rawExpr .dual p q).eval (matAlg hn) matPort] = _
    rw [h, inv_one]; rfl
  | meet =>
    change [some (inv (scalar 1)), some (inv (scalar 1)),
      some (add (inv (scalar 1)) (inv (scalar 1))), (rawExpr .meet p q).eval (matAlg hn) matPort] = _
    rw [h, inv_one, add_scalar]; rfl
  | splitP i =>
    change [some (inv (scalar 1)), some (scalar (ellP i (inv (scalar 1)))),
      (rawExpr (.splitP i) p q).eval (matAlg hn) matPort] = _
    rw [h, inv_one, ellP_scalar]; rfl

/-- Both occurrences of the low source contribute their own entry. -/
private theorem out_post (f : Form (a+1)) (p q : Nat) :
    post (matAlg hn) matPort (out f p q) = (outRows f).map (fun u => some u.mat) := by
  have low : (matAlg hn).src .low = scalar 1 := inv_one
  have last : (matAlg hn).un .inv (scalar 1) = scalar 1 := inv_one
  have corr : (matAlg hn).bin (.addLc f)
      ((matAlg hn).un .inv ((matAlg hn).bin .add (Spin.Mixed.rawUnit f) (scalar 1)))
      (scalar 1) = scalar 1 := by
    change add (inv (add (Spin.Mixed.rawUnit f) (scalar 1)))
      (scl 1 ((ops (tensorRep hn)).lc f)) = scalar 1
    rw [scl_one, Spin.Mixed.lc_eq _ (by omega)]
    exact Spin.Mixed.add_compl _
  simp only [out, post, raw_post, Expr.eval, raw_eval, low, Option.bind_some,
    Option.map_some, corr, last, outRows, List.map_append, List.append_assoc]
  rfl

/-- Exact local postorder, with no gate validity or port hypotheses. -/
theorem chunk_rows (g : Gate (a+1)) :
    Congruence.Boot.chunk hn g = (rows g).map (fun u => some (encode u.mat)) := by
  change Congruence.postBlock (arithmetic hn 1) coordPort (emit (fun _ => false) g) = _
  cases g
  case perm f p => exact MixedSchedule.Boot.perm_chunk hn f p
  all_goals
    simp only [emit, Lift.Mixed.compare, Congruence.postBlock, Option.elim, post_encode,
      seed_post, out_post, rows, List.map_append, List.map_map, List.append_nil] <;> rfl

#print axioms chunk_rows

end CCV.SeedCursor
