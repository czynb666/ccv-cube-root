import CCV.Congruence.Postorder
import CCV.Congruence.Network

namespace CCV.Congruence.Boot

open CCV.Spin CCV.Model CCV.Lift
open CCV.Lift.Mixed hiding decode
open CCV.Spin.Coordinates (Data encode decode arithmetic)

variable {m k : Nat} (hn : 3 ≤ m+1) {x : Nat → Bool} {gs : List (Gate (m+1))}
    {s : Store (Val (m+1))}

private def ones (_ : Nat) : Option (Data m) := some (encode (scalar 1))

/-- One gate, with no reads of other gates and no external input bits. -/
def chunk (g : Gate (m+1)) := postBlock (arithmetic hn 1) ones (emit (fun _ => false) g)

def table (gs : List (Gate (m+1))) := gs.flatMap (chunk hn)

theorem chunk_length (g : Gate (m+1)) : (chunk hn g).length = rows g := by
  rw [chunk, postBlock_length, size_eq]

theorem chunk_bound (g : Gate (m+1)) : (chunk hn g).length ≤ 17 := by
  rw [chunk, postBlock_length]; exact size_le _ _

theorem table_length (gs : List (Gate (m+1))) :
    (table hn gs).length = (gs.map rows).sum := by
  unfold table
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [List.flatMap_cons, List.length_append, chunk_length, ih, List.map_cons, List.sum_cons]

private theorem seed_value (t : Val (m+1)) :
    let A := arithmetic hn 1
    A.bin (.seed t) (A.src .high) (A.src .low) = encode (scalar 1) := by
  let S := (model hn).proj t
  change encode ((alg (model hn) (scalar 1)).bin (.seed t)
    (decode (encode (scalar 1))) (decode (encode (inv (scalar 1))))) = _
  rw [inv_one, Coordinates.recover (centered_scalar 1)]
  change encode (add (scl 1 S) (scl 1 (sub (scalar 1) S))) = _
  rw [scl_one, scl_one, Spin.Mixed.add_compl]

private theorem seed_list (t : Val (m+1)) :
    let A := arithmetic hn 1
    postBlock A ones (some (seed t), none) =
      [some (A.src .high), some (A.src .low), some (encode (scalar 1))] := by
  let A := arithmetic hn 1
  exact congrArg (fun z => [some (A.src .high), some (A.src .low), some z]) (seed_value hn t)

theorem input_independent (x : Nat → Bool) (g : Gate (m+1)) :
    postBlock (arithmetic hn 1) ones (emit x g) = chunk hn g := by
  cases g <;> try rfl
  case input i => exact (seed_list hn (.bit (x i))).trans (seed_list hn (.bit false)).symm

private theorem unit_inputs (tr : (mixed (m+1) x).Trace gs s) (g : Gate (m+1))
    (hp : ∀ p ∈ g.refs, ∃ u, s.out p = some u) :
    Inputs (arithmetic hn 1) (net x gs).ports.out (net x gs).rows ones (emit x g).refs := by
  have ht := (wiring (run_iff_trace.mpr tr)).1
  have loc := (unit_trace (tensorRep hn) (local_unit _ hn) tr).2
  intro p h
  obtain ⟨u, hu⟩ := hp p ((template _ x).scope g p h)
  obtain ⟨i, ha, hi, he⟩ := (loc p).address hu
  rw [hu, Option.map_some] at he
  refine ⟨i, ha, hi, ?_⟩
  have h' := (Coordinates.rows hn 1 ht i).trans he
  obtain ⟨b, hb⟩ := read_some (arithmetic hn 1) ht hi
  rw [hb, Option.map_some] at h'
  rw [hb, ones, ← Option.some.inj h', Coordinates.encode_decode]

private theorem trace_table (tr : (mixed (m+1) x).Trace gs s) :
    values (arithmetic hn 1) (net x gs).rows = table hn gs := by
  induction tr with
  | empty => rfl
  | @snoc pre u g z tr ev ih =>
    have hp := unit_inputs hn tr g (fun p h => (ev.live p h).1)
    rw [net, compile_snoc]
    change values (arithmetic hn 1)
      ((emit x g).flatten (net x pre).ports.out (net x pre).rows).1 = _
    rw [values_postBlock _ _ _ hp, ih, input_independent]
    simp only [table, List.flatMap_append, List.flatMap_singleton]

theorem table_eq (ok : run x gs = some s) :
    values (arithmetic hn 1) (net x gs).rows = table hn gs :=
  trace_table hn (run_iff_trace.mp ok)

/-- The absolute address uses only the prefix's row counts. The value at
    that address is given by the current gate alone. -/
theorem offset {pre tail : List (Gate (m+1))} {g : Gate (m+1)}
    (ok : run x (pre ++ g :: tail) = some s) (hk : k < rows g) :
    read (arithmetic hn 1) (net x (pre ++ g :: tail)).rows ((pre.map rows).sum + k) =
      (chunk hn g)[k]?.join := by
  unfold Lift.read
  rw [table_eq hn ok, table, List.flatMap_append, List.flatMap_cons]
  have he : (pre.flatMap (chunk hn)).length = (pre.map rows).sum := table_length hn pre
  rw [List.getElem?_append_right (by rw [he]; omega), he, Nat.add_sub_cancel_left,
    List.getElem?_append_left (by rw [chunk_length]; exact hk)]

#print axioms chunk_bound
#print axioms input_independent
#print axioms table_eq
#print axioms offset

end CCV.Congruence.Boot
