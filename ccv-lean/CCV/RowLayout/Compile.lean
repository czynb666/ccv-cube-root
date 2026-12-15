import CCV.RowLayout.Fields
import CCV.RowLayout.Network

namespace CCV.RowLayout
open Sharing Words Model Lift.Scalar

/-- Closed-form address of the root of a final-stage patch. No table of
    physical addresses or decoded records is supplied by the caller. -/
def outlet (w n m b : Nat) : Grid := fun i j =>
  root (b + (Encoding.height w n m + 2) * (columns n * slots (wide w n m)) +
    index n i j * slots (wide w n m)) (wide w n m)

def address (w n m : Nat) := outlet w n m (inputs w n m)
def acceptPin (w n m : Nat) := address w n m (11*n + 2*n) 0

def Collects (v : Trace) (ρ : Env) (b d w n m cap : Nat) (u : Grid) : Prop :=
  ∀ i, i < bands n → ∀ j, j < pitch n →
    Bit v ρ b d (u i j) (.lit (output w n m cap ρ i j))

private def retag {α : Type} (p : Build α) (u : Nat → Grid) : Build Grid := fun b =>
  ⟨(p b).size, (p b).gate, u b⟩

def frontB (w n m cap : Nat) (src : Bus) : Build Grid :=
  retag ((plan w n m cap).build src (steps w n m)) (outlet w n m)

variable {w n m i j b d z cap : Nat} {ρ x : Env} {v : Trace} {u : Grid} {src : Bus}
  {gs : List BGate} {s : Store Bool} {desc ext : List Bool}

private theorem retag_spec {α : Type} {p : Build α} {N : Nat} {q : Nat → Grid}
    {P : Prop} {Q : Grid → Prop} (h : Spec v b p N (fun _ => P)) (f : P → Q (q b)) :
    Spec v b (retag p q) N Q := by
  intro e
  obtain ⟨sz, safe, hp⟩ := h e
  exact ⟨sz, safe, f hp⟩

theorem eval_lit {C : Replay.Dag} {xs : List Bool} {t : Bool}
    (h : Bit (dagTrace C xs) ρ b d i (.lit t)) : C.eval xs i = t := h.eval

theorem front_out (w n m cap b : Nat) (src : Bus) :
    (frontB w n m cap src b).out = outlet w n m b := rfl

theorem front_size (w n m cap b : Nat) (src : Bus) :
    (frontB w n m cap src b).size = gates w n m := rfl

private theorem read_wires
    (h : Rep v ((plan w n m cap).run ρ (steps w n m)) b d (offset w n m (steps w n m))
      ((plan w n m cap).wire z src) Expr.var) :
    Collects v ρ b d w n m cap (outlet w n m z) := by
  intro i hi j hj
  have ht : reg w n m (Encoding.height w n m+2) i j < offset w n m (steps w n m) :=
    reg_lt w m _ hi hj
  have eq : (plan w n m cap).wire z src (reg w n m (Encoding.height w n m+2) i j) =
      outlet w n m z i j := (plan w n m cap).wire_row z src _ _
  have hx := h _ ht
  rw [eq] at hx
  rw [output, stage, state, truncate, ite_eq_left ht]
  exact ⟨hx.lt, hx.eval, hx.depth⟩

theorem front_spec (cap : Nat) (hx : Rep v ρ b d (inputs w n m) src Expr.var) :
    Spec v b (frontB w n m cap src) (gates w n m)
      (Collects v ρ (b+gates w n m) (d+depth w n m) w n m cap) := by
  exact retag_spec ((plan w n m cap).build_spec (plan_valid w n m cap) hx) read_wires

theorem collected (w n m cap : Nat) (xs : List Bool) :
    Collects (dagTrace (dag w n m cap) xs) (inputEnv xs)
      (dag w n m cap).size (depth w n m) w n m cap (address w n m) :=
  read_wires ((plan w n m cap).compiled (plan_valid w n m cap) xs).2

theorem Collects.fields (h : Collects v ρ b d w n m cap u) (a : Raw w n m ρ x gs) :
    Fields v ρ b d n u (IntegerValue.program (net x gs).rows) (net x gs).ports.out := by
  refine ⟨a.topo, fun _ _ e => a.out_lt e, ?_, ?_⟩
  · intro i hi j hj
    have t := h i (by unfold bands; omega) j hj
    rwa [output_row a cap hi hj] at t
  · intro p hp j hj
    have hj' := Nat.lt_trans hj (pitch_bounds n).2.1
    have t := h (11*n+p) (by unfold bands; omega) j hj'
    rwa [output_port a cap hp hj'] at t

theorem compile_bits (cap : Nat) (hd : Encoding.decodeBits w n desc = some gs)
    (hx : Encoding.Inputs ext.length gs) (hr : bRun (Encoding.codeInput ext) gs = some s) :
    let C := dag w n ext.length cap
    let a := net (Encoding.codeInput ext) gs
    Fields (dagTrace C (desc ++ ext)) (inputEnv (desc ++ ext)) C.size (depth w n ext.length)
      n (address w n ext.length) (IntegerValue.program a.rows) a.ports.out :=
  (collected w n ext.length cap (desc ++ ext)).fields (Raw.from_bits hd hx hr)

theorem accept_iff (hw : desc.length = n * Encoding.stride w) (ext : List Bool) (cap : Nat) :
    (dag w n ext.length cap).eval (desc ++ ext) (acceptPin w n ext.length) = true ↔
    ∃ gs, Encoding.decodeBits w n desc = some gs ∧ Encoding.Inputs ext.length gs ∧
      gs.countP BGate.isCmp ≤ cap ∧ ∃ s, bRun (Encoding.codeInput ext) gs = some s := by
  have := (pitch_bounds n).1
  have e := eval_lit (collected w n ext.length cap (desc ++ ext) (11*n+2*n) (by unfold bands; omega)
    0 (by omega))
  rw [acceptPin, e, output_accept _ _ _ _ _ (Encoding.codeInput ext), decode_append hw ext]

#print axioms front_out
#print axioms front_size
#print axioms front_spec
#print axioms compile_bits
#print axioms accept_iff

end CCV.RowLayout
