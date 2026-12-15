import CCV.TreeCursor.Relation
import CCV.TreeCursor.Startup

namespace CCV.TreeCursor.Shape
open Registers Replay Sharing IndexExpr Generator

variable (s : Shape)

def request (z p q : Nat) := p * RowLayout.pitch (s.N z) + q
def address (z p q : Nat) := RowLayout.address (s.W z) (s.N z) (s.M z) (11*s.N z+p) q

def locate : Expr 1 :=
  let d := Rows.pitch s.n.wk
  Rows.outlet s.w.wk s.n.wk s.m.wk s.prefixLen (11*s.n.wk + Expr.idNo/d) (Expr.idNo%d)

def width := s.route.wordSize s.locate s.power
def space (z : Nat) := s.route.work s.locate s.power z (RowLayout.depth (s.W z) (s.N z) (s.M z))

variable {s} {z p q : Nat}

theorem locate_eq (s : Shape) (z p : Nat) (hq : q < RowLayout.pitch (s.N z)) :
    s.locate.eval z (arg (s.request z p q)) = s.address z p q := by
  let x := arg (s.request z p q)
  have hd : (Rows.pitch s.n.wk).eval z x = RowLayout.pitch (s.N z) := by
    rw [Rows.eval_pitch, eval_closed]; rfl
  have ep : (11*s.n.wk + Expr.idNo / Rows.pitch s.n.wk).eval z x = 11*s.N z+p := by
    change 11*s.n.wk.eval z x + s.request z p q / (Rows.pitch s.n.wk).eval z x = _
    rw [hd, request, (lane_unpack p hq).1, eval_closed]
    rfl
  have eq : (Expr.idNo % Rows.pitch s.n.wk).eval z x = q := by
    change s.request z p q % (Rows.pitch s.n.wk).eval z x = _
    rw [hd, request, (lane_unpack p hq).2]
  unfold x at ep eq
  rw [locate, Rows.eval_outlet, ep, eq, eval_prefix, eval_closed, eval_closed, eval_closed]
  rfl

theorem request_lt (hp : p < 2*s.N z) (hq : q < RowLayout.pitch (s.N z)) :
    s.request z p q < (z+2)^s.power := by
  let a := s.table z
  have hu : s.request z p q < a.width :=
    lane_bound (show p < RowLayout.bands (s.N z) by unfold RowLayout.bands; omega) hq
  have hx : a.width ≤ a.stride := Nat.le_mul_of_pos_right _ (slots_pos _)
  have hy : a.stride ≤ (s.H z + 3) * a.stride := Nat.le_mul_of_pos_left _ (by omega)
  have hz : a.width ≤ (s.family z).size :=
    Nat.le_trans hx (Nat.le_trans hy (Nat.le_add_left _ _))
  exact Nat.lt_trans (Nat.lt_of_lt_of_le hu hz) (s.size z)

/-- End-to-end evaluation of a logical port field in the independent mixed
    family, including the address computation and both stack maxima. -/
theorem evaluate (xs : List Bool) (hp : p < 2*s.N z) (hq : q < RowLayout.pitch (s.N z)) :
    let w := s.width z
    let g := s.route.gen
    let start := Boot.start s.locate.pin.gen g (parameter z) (word w (s.request z p q))
    ∃ b t, (b = true ↔ Sheet.bit (s.W z) (s.N z) (s.M z) (inputEnv xs) p q) ∧
      Run.iter (Boot.next (parameter z) xs) start t = some (.eval (final g (word w (s.address z p q)) b)) ∧
      Run.peak (Boot.next (parameter z) xs) Boot.live start t ≤ s.space z ∧
      Boot.workspace (parameter z) xs start t ≤ 9*s.space z+16 := by
  obtain ⟨hu, he, hd⟩ := Sheet.readout (s.W z) (s.M z) xs hp hq
  obtain ⟨t, ht⟩ := s.route.evaluate s.locate s.power (d := s.blend z) xs (Nat.le_of_lt (s.size z))
    (s.inputs z) (s.blend_spec z) (request_lt hp hq) (s.locate_eq z p hq) hu hd
  exact ⟨_, t, he, ht⟩

def scalePower (s : Shape) := (Rows.scale s.w s.n s.m).degree 0

theorem height_le (s : Shape) (z : Nat) : s.H z ≤ s.scalePower * sizeBits z := by
  let e := Rows.scale s.w s.n s.m
  have h := (e.small_of_bound 0 z Fin.elim0 (fun i => i.elim0) (polynomial_fit z (e.degree 0))).lt
  have he : e.eval z Fin.elim0 = Encoding.scale (s.W z) (s.N z) (s.M z) := Rows.eval_scale ..
  rw [he] at h
  exact (Nat.log2_lt (show Encoding.scale (s.W z) (s.N z) (s.M z) ≠ 0 by
    unfold Encoding.scale; omega)).mpr h

theorem depth_le (s : Shape) (z : Nat) : RowLayout.depth (s.W z) (s.N z) (s.M z) ≤
    (s.scalePower+3) * (16*s.scalePower+53) * (sizeBits z)^2 := by
  have hh := s.height_le z
  have hp : 0 < sizeBits z := Nat.succ_pos _
  have h1 : s.H z + 3 ≤ (s.scalePower+3)*sizeBits z := by rw [Nat.add_mul]; omega
  have h2 : 16*s.H z + 52 + 1 ≤ (16*s.scalePower+53)*sizeBits z := by
    rw [Nat.add_mul, Nat.mul_assoc]; omega
  refine Nat.le_trans (Nat.mul_le_mul h1 h2) (Nat.le_of_eq ?_)
  rw [Nat.mul_mul_mul_comm, Nat.pow_two]

#print axioms locate_eq
#print axioms request_lt
#print axioms evaluate
#print axioms height_le
#print axioms depth_le

end CCV.TreeCursor.Shape
