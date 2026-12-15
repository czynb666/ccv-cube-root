import CCV.BooleanUniform
import CCV.NamedCursor.Main
import CCV.FullGraph.Answers

namespace CCV.Headers
open IndexExpr Replay
open IndexExpr.Shape (dim)

/-- A size request is the zero word. Both the actual run and decoding of
    the entire output word are required, not just equality modulo its width. -/
def Count (g : Gen) (k c z n : Nat) : Prop :=
  let W := k * sizeBits z
  num (word W n) = n ∧ Run g.step g.cost (c * sizeBits z)
    (g.start (parameter z) none (word W 0)) (g.stop .inp (word W n))

def gen (a : Expr 0) := a.wk.pin.gen
def exponent (a : Expr 0) := a.wk.pin.exponent 0
def factor (a : Expr 0) := a.wk.pin.regs * exponent a + 1

theorem encode (a : Expr 0) (z : Nat) : Count (gen a) (exponent a) (factor a) z (dim a z) := by
  have hi : 0 < (z+2)^0 := Nat.zero_lt_one
  have hd : a.wk.degree 0 ≤ exponent a := Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..)
  have hu := (a.wk.small_of_bound 0 z (arg 0) (fun _ => hi) (Expr.fit_degree z hd)).lt
  have hr := a.wk.returns 0 hi
  have he : a.wk.eval z (arg 0) = dim a z := FullGraph.Packet.wk a z 0
  rw [he] at hu hr
  exact ⟨num_word hu,hr⟩

theorem records : ∃ (g : Gen) (k c : Nat), ∀ w n m cap,
    Count g k c (LayerCursor.Packed.encode w n m cap) (BooleanGraph.net w n m cap).size := by
  let S := LayerCursor.Packed.shape
  let b := LayerCursor.Header.menu S (LayerCursor.depthExpr S)
  let expr : Expr 0 := b.subst (fun _ => .lit 3)
  refine ⟨gen expr,exponent expr,factor expr,?_⟩
  intro w n m cap
  have he : dim expr (LayerCursor.Packed.encode w n m cap) = (BooleanGraph.net w n m cap).size := by
    let q := LayerCursor.Packed.represents w n m cap
    have h := LayerCursor.Header.eval LayerCursor.Packed.shape (LayerCursor.depthExpr LayerCursor.Packed.shape)
      (LayerCursor.Packed.encode w n m cap) .count
    rw [q.graph,q.depth_eq] at h
    unfold dim expr
    rw [Expr.eval_subst]
    exact h
  rw [← he]
  exact encode _ _

theorem named : ∃ (g : Gen) (k c : Nat), ∀ m w n s,
    Count g k c (NamedCursor.Packet.pack m w n s) (NamedGraph.net m w n s).size := by
  let p := NamedCursor.Packet.plan
  refine ⟨gen p.countCode,exponent p.countCode,factor p.countCode,?_⟩
  intro m w n s
  rw [← NamedCursor.Packet.net_eq,← NamedCursor.Plan.countCode_eq]
  exact encode _ _

theorem mixed (e d : Nat) : ∃ (g : Gen) (k c : Nat), ∀ m P j (hn : 3 ≤ j+1),
    Count g k c (FullGraph.Packet.pack m P j) (FullGraph.net hn e d m P).size := by
  let u := FullGraph.Packet.extent e d
  refine ⟨gen u,exponent u,factor u,?_⟩
  intro m P j hn
  rw [← FullGraph.Packet.extent_eq]
  exact encode _ _

#print axioms records
#print axioms named
#print axioms mixed

end CCV.Headers
