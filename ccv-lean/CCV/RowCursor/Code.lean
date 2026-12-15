import CCV.RowCursor.Build

namespace CCV.RowCursor
open IndexExpr Registers Replay Sharing MuxCursor TreeCursor

namespace Flow
variable (p : Flow 1)

def load : Vec (p.dim+1) (p.dim+1) :=
  Embed.pad p.dim (.lit 0) 0 (Vec.comp p.entry (fun _ => .var 0))

def loop : Loop (p.dim+1) :=
  (Act.pre (Nat.le_refl p.dim) (p.act.tag p.dim 0)).loop 0 p.load

def code (r : Nat) : Code := ⟨p.dim+1, p.loop, max 1 (max r (p.power r))⟩

theorem initial (z i : Nat) :
    p.loop.initial z i = Embed.pad p.dim 0 0 (Vec.read p.entry z (arg i)) := by
  change Vec.read p.load z (Registers.start 0 i) = _
  rw [load, Vec.read_pad, Vec.read_comp]
  have e : Vec.read (fun _ : Fin 1 => (Expr.var 0 : Expr (p.dim+1))) z (Registers.start 0 i) =
      arg i := by
    funext j
    change Registers.start (0 : Fin (p.dim+1)) i 0 = i
    exact put_at ..
  rw [e]

theorem radius_le (r : Nat) : r ≤ (p.code r).radius :=
  Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)

theorem spec {z i r : Nat} {g : Gate} (hi : i < (z+2)^r) (h : p.Gives r z (arg i) g) :
    (p.code r).Spec z i g := by
  let R := (p.code r).radius
  have hr : 1 ≤ R := Nat.le_max_left ..
  have he : p.power r ≤ R := Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..)
  refine ⟨Nat.lt_of_lt_of_le hi (Nat.pow_le_pow_right (by omega) (p.radius_le _)), ?_⟩
  change p.loop.Returns R z g (p.loop.initial z i)
  rw [initial, loop]
  apply Act.Runs.returns
  refine Act.Runs.pad ?_ (Nat.zero_le 1) hr (h R he)
  intro y
  rw [Act.eval_pre, Act.eval_tag]

end Flow

namespace Term
variable (e : Term 1) (inputs full cut cells b j : Expr 1) (r : Nat)

def code : Code := (e.build (Vec.vars 1) inputs full cut cells b j).code r

theorem radius_le : r ≤ (e.code inputs full cut cells b j r).radius := Flow.radius_le ..

theorem spec (L : Layers) {z i h : Nat} (hi : i < (z+2)^r)
    (hin : inputs.eval z (arg i) = L.inputs) (hf : full.eval z (arg i) = slots L.height)
    (hc : cells.eval z (arg i) = slots h) :
    (e.code inputs full cut cells b j r).Spec z i
      (slot (L.wire L.inputs id) h
        (Encoding.Circuit.clip (cut.eval z (arg i)) (e.eval z (arg i)))
        (b.eval z (arg i)) (j.eval z (arg i))) := by
  apply Flow.spec _ hi
  have hx : FitsAt z r (arg i) := fun _ => hi
  let B := slots h + b.eval z (arg i) + j.eval z (arg i) + 1
  exact e.tracks (Vec.vars 1) inputs full cut (arg i) hx L hin hf B cells b j h hc
    (by unfold B; omega) (by unfold B; omega)

#print axioms spec
end Term
end CCV.RowCursor
