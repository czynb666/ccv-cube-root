import CCV.RowLayout.Format
import CCV.Sharing.Address

namespace CCV.RowLayout
open Sharing Words SeriesDag

/-- A single postcondition for standalone and compositional compilers.
    The indices in `u` are physical gate addresses, not arithmetic row numbers. -/
structure Fields (v : Trace) (ρ : Env) (b d n : Nat) (u : Grid)
    (g : Nat → Series.Row) (out : Nat → Option Nat) : Prop where
  topo : Series.Topo (11*n) g
  bound : ∀ p r, out p = some r → r < 11*n
  row : ∀ i, i < 11*n → ∀ j, j < pitch n →
    Bit v ρ b d (u i j) (.lit (rowQuery (11*n) j (g i)))
  port : ∀ p, p < 2*n → ∀ j, j < 1 + Series.rounds (11*n) →
    Bit v ρ b d (u (11*n+p) j) (.lit (optionBit j (out p)))

def rowBus (n : Nat) (u : Grid) : Bus := fun j =>
  u (j / stride (11*n)) (j % stride (11*n))

def portBus (n : Nat) (u : Grid) (p : Nat) : Bus := u (11*n+p)

def maskBus (n : Nat) (u : Grid) (i : Nat) : Bus := fun j => u i (stride (11*n) + j)

def pins (n : Nat) (u : Grid) : Pins := Layout.collect (11*n) (maskBus n u)

variable {v : Trace} {ρ : Env} {b d n i j p : Nat} {u : Grid}
  {g : Nat → Series.Row} {out : Nat → Option Nat}

theorem Fields.packed (h : Fields v ρ b d n u g out) (hi : i < 11*n) (hj : j < stride (11*n)) :
    Bit v ρ b d (rowBus n u (i*stride (11*n)+j)) (.lit (recordBit (Series.rounds (11*n)) j (g i))) := by
  obtain ⟨hl, hr⟩ := lane_unpack i hj
  have hrw := h.row i hi j (Nat.lt_of_lt_of_le hj (Nat.le_add_right _ _))
  rw [rowQuery, ite_eq_left hj] at hrw
  rw [rowBus, hl, hr]
  exact hrw

theorem Fields.read_layout (h : Fields v ρ b d n u g out) (hi : i < 11*n) :
    readLayout (11*n) (v.val ∘ rowBus n u) i = g i := by
  apply readRow_eq (h.topo i hi) hi
  intro j hj
  rw [rowView, Nat.mod_eq_of_lt hj]
  exact (h.packed hi hj).eval

theorem Fields.present (h : Fields v ρ b d n u g out) (hp : p < 2*n) :
    Bit v ρ b d (portBus n u p 0) (.lit (out p).isSome) := by
  have hz := h.port p hp 0 (by omega)
  cases e : out p <;> rw [e] at hz <;> exact hz

theorem Fields.read_port (h : Fields v ρ b d n u g out) (hp : p < 2*n) :
    readPort (Series.rounds (11*n)) (v.val ∘ portBus n u p) = out p := by
  apply readPort_eq (fun r hr => Nat.lt_of_lt_of_le (h.bound p r hr) (Series.rounds_cover _))
  exact fun j hj => (h.port p hp j hj).eval

theorem Fields.mask (h : Fields v ρ b d n u g out) (hi : i < 11*n)
    (hj : j < Layout.signals (11*n)) :
    Bit v ρ b d (maskBus n u i j) (.lit (maskBit (11*n) j (g i))) := by
  have hm := h.row i hi (stride (11*n)+j) (Nat.add_lt_add_left hj _)
  rw [rowQuery, ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _)), Nat.add_sub_cancel_left] at hm
  exact hm

theorem Fields.knows (h : Fields v ρ b d n u g out) : Knows v ρ b d (11*n) (pins n u) g := by
  constructor
  · intro i hi
    exact h.mask hi (show 0 < Layout.signals (11*n) by unfold Layout.signals; omega)
  · intro i hi
    exact h.mask hi (show 1 < Layout.signals (11*n) by unfold Layout.signals; omega)
  · intro i hi j hj
    have t := h.mask hi (show 2+j < Layout.signals (11*n) by unfold Layout.signals; omega)
    rw [maskBit, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      Nat.add_sub_cancel_left] at t
    exact t
  · intro i hi j hj
    have t := h.mask hi (show 2+11*n+j < Layout.signals (11*n) by unfold Layout.signals; omega)
    rw [maskBit, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega), Nat.add_sub_cancel_left] at t
    exact t
  · intro i hi j hj
    have t := h.mask hi (show 2+11*n+11*n+j < Layout.signals (11*n) by unfold Layout.signals; omega)
    rw [maskBit, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), Nat.add_sub_cancel_left] at t
    exact t

#print axioms Fields.read_layout
#print axioms Fields.present
#print axioms Fields.read_port
#print axioms Fields.knows

end CCV.RowLayout
