import CCV.NamedCursor.Signal
import CCV.NamedCursor.Driver

namespace CCV.NamedCursor.Plan
open NamedGraph Engine Replay IndexExpr Registers Sharing
open CCV.MuxCursor.Plan (closed eval_closed)
open CCV.MuxCursor (Code)

variable (P : NamedCursor.Plan)

def dims : Dims := ⟨closed P.m, closed P.w, closed P.n, closed P.s⟩
def widthCode := (P.m+P.w+P.n).top * 2
def radius := max P.degree ((64*P.widthCode).degree 0)

def loader : Fin 11 → E :=
  let a : E := closed (Roots.lengthCode P.m P.w P.n)
  let c : E := closed (Roots.depthSlots P.m P.w P.n)
  let d := Expr.var 0 - a
  frame (startLane (d/c)) c (a+(d/c)*c) (d%c)

def walker : Code := ⟨11, P.dims.table.loop P.loader, P.radius⟩
def encoder := Front.program P.m P.w P.n P.s P.degree P.walker

theorem room (z : Nat) : 64 * 2 ^ Encoding.Extra.Named.size (P.M z) (P.W z) (P.N z) < (z+2)^P.radius := by
  have h := ((64*P.widthCode).small_of_bound 0 z (fun _ => 0) (fun j => Fin.elim0 j)
    (Nat.pow_le_pow_right (by omega) (Nat.le_max_right P.degree _))).lt
  rw [Encoding.Extra.Named.size, Encoding.Extra.width, Nat.pow_succ]
  exact h

def ctx (z : Nat) : Engine.Context where
  vm := ⟨P.dims.table.loop P.loader, P.radius, z, tape (P.M z) (P.W z) (P.N z)⟩
  m := P.M z
  w := P.W z
  n := P.N z
  s := P.S z
  cut := rfl
  room := P.room z

theorem dims_fit (z : Nat) : P.dims.Fits (P.ctx z) :=
  ⟨eval_closed P.m z,eval_closed P.w z,eval_closed P.n z,eval_closed P.s z⟩

theorem loaded (z i : Nat) :
    let a := tape (P.M z) (P.W z) (P.N z)
    let c := slots (height (P.M z) (P.W z) (P.N z))
    let p := (i-a)/c
    P.walker.body.initial z i = frame (startLane p) c (a+p*c) ((i-a)%c) := by
  intro a c p
  let x : X := start 0 i
  let t : E := closed (Roots.lengthCode P.m P.w P.n)
  let u : E := closed (Roots.depthSlots P.m P.w P.n)
  let d := Expr.var 0 - t
  have ht : t.eval z x = a := eval_closed ..
  have hu : u.eval z x = c := (eval_closed ..).trans (Roots.eval_slots P.m P.w P.n z (fun _ => 0))
  change (fun k => (frame (startLane (d/u)) u (t+(d/u)*u) (d%u) k).eval z x) = _
  rw [eval_frame]
  change frame (startLane ((i - t.eval z x) / u.eval z x)) (u.eval z x)
    (t.eval z x + (i-t.eval z x)/u.eval z x * u.eval z x) ((i-t.eval z x)%u.eval z x) = _
  rw [ht,hu]

theorem first_small (z : Nat) : (P.first z).size < (z+2)^P.radius := by
  have hi := Nat.lt_of_le_of_lt (show (P.first z).size ≤ (P.family z).size from
    Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..))
    (show (P.family z).size < (z+2)^P.degree by
      rw [← P.span_eq]
      exact (P.span.small_of_bound 0 z (fun _ => 0) (fun j => Fin.elim0 j)
        (Nat.pow_le_pow_right (by omega) (Nat.le_max_right ..))).lt)
  exact Nat.lt_of_lt_of_le hi (Nat.pow_le_pow_right (by omega) (Nat.le_max_left ..))

variable {z i : Nat}

theorem walker_spec (lo : tape (P.M z) (P.W z) (P.N z) ≤ i) (hi : i < (P.first z).size) :
    P.walker.Spec z i ((P.first z).gate i) := by
  have hs := P.first_small z
  refine ⟨Nat.lt_trans hi hs, ?_⟩
  let a := tape (P.M z) (P.W z) (P.N z)
  let h := height (P.M z) (P.W z) (P.N z)
  let c := slots h
  let p := (i-a)/c
  let j := (i-a)%c
  let b := a+p*c
  let k := lanes (P.M z) (P.W z) (P.N z)
  have he : (P.first z).size = a+k*c := Front.size ..
  have pos : 0 < c := slots_pos _
  change a ≤ i at lo
  have hp : p < k := (Nat.div_lt_iff_lt_mul pos).mpr (by omega)
  have hj : j < c := Nat.mod_lt _ pos
  have hb : b+c < (z+2)^P.radius := by
    have le := Nat.mul_le_mul_right c hp
    rw [Nat.succ_mul] at le
    unfold b; omega
  have hv : b+j = i := by
    unfold b p j
    rw [Nat.add_assoc, Nat.mul_comm, Nat.div_add_mod, Nat.add_sub_of_le lo]
  have ht := interpret P.dims (P.ctx z) (P.dims_fit z) P.loader rfl (i := p) hp
    (show p < (z+2)^P.radius by have := Nat.div_le_self (i-a) c; unfold p; omega)
  have hg := Front.slot_gate (m := P.M z) (w := P.W z) (n := P.N z) (P.S z) hp hj
  change (P.first z).gate (b+j) = _ at hg
  rw [hv] at hg
  rw [P.loaded, hg]
  exact ht h b j hb hj

/-- Front.program handles inputs and a shallow fast path. The recursive
    walker covers every postorder slot, not just the complement. -/
theorem encodes (z : Nat) : P.Encodes P.encoder z := by
  intro i hi
  refine Front.spec P.walker hi (P.first_fit hi) ?_
  intro hn
  exact P.walker_spec (Nat.le_of_not_lt fun h => hn (.inl h)) hi

theorem encoder_uniform : LogUniform P.encoder.gen P.first P.encoder.exponent P.encoder.budget := by
  refine Code.uniform (family := P.first) P.encoder P.degree
    (Front.radius_le P.m P.w P.n P.s P.degree P.walker) ?_ ?_ (fun z => P.encodes z)
  · intro z
    exact Nat.le_trans (Nat.le_add_right ..) (Nat.le_trans (Nat.le_add_right ..) (P.size z))
  · intro z
    have h := P.inputs z
    rw [family, raw, splice, extend_inputs, body, splice, extend_inputs] at h
    exact h

#print axioms room
#print axioms loaded
#print axioms walker_spec
#print axioms encodes
#print axioms encoder_uniform

end CCV.NamedCursor.Plan
