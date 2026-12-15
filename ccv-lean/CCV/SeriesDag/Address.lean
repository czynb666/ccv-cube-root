import CCV.SeriesDag.GraphDepth

namespace CCV.SeriesDag.Encoded
open Sharing RowLayout

private theorem pack_size {C : Replay.Dag} {a : Build Bus} {k : Nat} (h : Mantissa.Built C a k) :
    (a C.size).size = k := Nat.add_left_cancel (show C.size + (a C.size).size = C.size + k from h.size)

private theorem mux_roots {a : Build Bus} {src : Nat → Bus} {b k M N : Nat}
    (h : (seqB a (fun r => parB k (muxN M) (fun i => muxB M (src i) r)) b).size = N+k*muxN M)
    (i : Nat) : (seqB a (fun r => parB k (muxN M) (fun j => muxB M (src j) r)) b).out i =
      root (b+N+i*muxN M) (muxHeight M) := by
  have he : (a b).size = N := Nat.add_right_cancel (show (a b).size+k*muxN M = N+k*muxN M from h)
  change root (b+(a b).size+i*muxN M) (muxHeight M) = _
  rw [he]

/-- The final data address can be computed from the shape and the requested
    port without constructing the result bank or evaluating any gate. -/
def valuePin (w n m cap i : Nat) :=
  let base := inputs w n m + RowLayout.cost w n m
  let bank := Dynamic.runN (11*n) (BooleanValue.rounds (min n cap))
  root (base+bank+i*muxN (11*n)) (muxHeight (11*n))

theorem values_eq (w n m cap i : Nat) : values w n m cap i = valuePin w n m cap i := by
  let u := terminal w n m
  let h := BooleanValue.rounds (min n cap)
  have he := mux_roots (a := Dynamic.runB (11*n) h (pins n u)) (N := Dynamic.runN (11*n) h)
    (k := 2*n) (src := portBus n u) (M := 11*n) (b := (circuit w n m cap).size)
    (pack_size (graph_built w n m cap).1) i
  apply he.trans
  rw [(size_exact w n m cap).2]
  rfl

private theorem split_realizes {C : Replay.Dag} {a : Build Bus} {tailB : Bus → Build Bus} {k : Nat}
    (W space : Nat) (g : Replay.Gen) (params : List Bool) (h : Mantissa.Built C (seqB a tailB) k) :
    g.Realizes params (compile C (seqB a tailB)) W space ↔ g.Realizes params C W space ∧
      PackRuns g params W space C.size (a C.size) ∧
      PackRuns g params W space (C.size+(a C.size).size) (tailB (a C.size).out (C.size+(a C.size).size)) :=
  (extend_realizes_iff (d := C) h.safe).trans
    (and_congr_right fun _ => PackRuns.seq_iff (p := a) (f := tailB))

/-- Split the remaining uniformity obligation into prefix and suffix queries
    on the same generator, parameter tape, address width and space budget. -/
theorem realizes_iff (w n m cap W space : Nat) (g : Replay.Gen) (params : List Bool) :
    let C := circuit w n m cap
    let a := Dynamic.runB (11*n) (BooleanValue.rounds (min n cap)) (pins n (terminal w n m))
    let tailB := fun r => parB (2*n) (muxN (11*n))
      (fun i => muxB (11*n) (portBus n (terminal w n m) i) r)
    g.Realizes params (graph w n m cap) W space ↔ g.Realizes params C W space ∧
      PackRuns g params W space C.size (a C.size) ∧
      PackRuns g params W space (C.size+(a C.size).size) (tailB (a C.size).out (C.size+(a C.size).size)) := by
  intro C a tailB
  exact split_realizes (C := C) (a := a) (tailB := tailB) (k := finishN n (min n cap))
    W space g params (graph_built w n m cap).1

#print axioms values_eq
#print axioms realizes_iff

end CCV.SeriesDag.Encoded
