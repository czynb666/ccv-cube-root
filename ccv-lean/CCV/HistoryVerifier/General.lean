import CCV.HistoryVerifier.Space
import CCV.HistoryVerifier.Drive
import CCV.HistoryVerifier.Workspace
import CCV.Capacity.Choose

namespace CCV.HistoryVerifier
open Replay Prog

/-- `Capacity.blocks T` is the unique integer `r` with
    `(r-1)^3 ≤ T < r^3`. The order includes the zero-clock case. -/
def order (T p U d : Nat) := p + U + Capacity.blocks T * sizeBits T ^ d

theorem log_order (T p U : Nat) {d : Nat} (hd : 1 ≤ d) : sizeBits T ≤ order T p U d := by
  have h := Nat.pow_le_pow_right (show 0 < sizeBits T from Nat.succ_pos _) hd
  rw [Nat.pow_one] at h
  exact Nat.le_trans h (Nat.le_trans (Nat.le_mul_of_pos_left _ (Capacity.blocks_pos T))
    (Nat.le_add_left ..))

namespace Instance

variable {e : Instance} {legal : Semantics} {w H J d : Nat}

theorem terminates (hd : e.d.Implements legal w) (t : Fin (e.T+1)) (q : Bit e.M e.T) :
    Acc (e.search t q).Next (e.search t q).start := by
  obtain ⟨_, hr, _⟩ := search_run hd t q
  exact hr.terminates

/-- The whole executable. The implementation theorem supplies only an
    erased termination proof, not a decision or a successful candidate. -/
def solve (e : Instance) (hd : e.d.Implements legal w) (t : Fin (e.T+1)) (q : Bit e.M e.T) :
    Option Bool :=
  (Prog.drive (e.search t q) (e.search t q).start (terminates hd t q)).join

theorem solve_spec (hd : e.d.Implements legal w) (t : Fin (e.T+1)) (q : Bit e.M e.T) :
    (e.search t q).Runs (e.space w) (e.solve hd t q) ∧
    (e.Promise legal ↔ e.solve hd t q = some (truth e.x t q)) ∧
    (¬e.Promise legal ↔ e.solve hd t q = none) := by
  obtain ⟨v, hr, h⟩ := search_run hd t q
  have he : e.solve hd t q = v := by rw [solve, hr.drive_eq]; rfl
  rw [he]; exact ⟨hr, h⟩

def liveFactor (M : Machine) (g : Gen) (H J : Nat) := 2*J + overhead M g * (H+4)

def factor (M : Machine) (g : Gen) (H J : Nat) := 32*(liveFactor M g H J+1)

def Shape (e : Instance) (H : Nat) : Prop :=
  sizeBits e.d.L + 2*sizeBits e.d.n + e.d.params.length ≤ H * sizeBits e.T

theorem estimate (hx : e.x.length ≤ e.T) (hshape : e.Shape H) (hd : 1 ≤ d)
    (hw : w ≤ J * (Capacity.blocks e.T * sizeBits e.T ^ d)) :
    e.space w ≤ liveFactor e.M e.gen H J * order e.T e.p e.U d := by
  let B := order e.T e.p e.U d
  have log := log_order e.T e.p e.U hd
  have pos : 1 ≤ B := Nat.le_trans (Nat.succ_pos _) log
  have lp : e.p + e.U ≤ B := Nat.le_add_right ..
  have h₁ := Nat.le_trans hshape (Nat.mul_le_mul_left H log)
  have h₂ := Nat.le_trans (log_mono hx) log
  have h₃ : e.short ≤ (H+4)*B := by
    rw [Nat.add_mul, short]
    change _ ≤ H*B at h₁
    change _ ≤ B at h₂ log
    omega
  have h₄ : w ≤ J*B := Nat.le_trans hw (Nat.mul_le_mul_left J (Nat.le_add_left ..))
  refine Nat.le_trans (e.space_le w) ?_
  rw [liveFactor, Nat.add_mul, Nat.mul_assoc 2, Nat.mul_assoc (overhead _ _)]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ h₄) (Nat.mul_le_mul_left _ h₃)

def Measured (e : Instance) (t : Fin (e.T+1)) (q : Bit e.M e.T) (B : Nat) : Prop :=
  let p := e.search t q
  ∃ n z, Run.iter p.step p.start n = some z ∧ p.step z = none ∧
    p.read z = some (some (truth e.x t q)) ∧ Run.peak p.step p.cost p.start n ≤ B ∧ p.workspace n ≤ B

/-- Transfer for another static grammar: provide only a network program
    on ordinary tapes, including its legality output on malformed inputs. -/
theorem history_of_device (hd : e.d.Implements legal w)
    (hx : e.x.length ≤ e.T) (hs : e.Shape H) (hdp : 1 ≤ d)
    (hw : w ≤ J * (Capacity.blocks e.T * sizeBits e.T ^ d)) (ok : e.Promise legal)
    (t : Fin (e.T+1)) (q : Bit e.M e.T) :
    e.solve hd t q = some (truth e.x t q) ∧
    e.Measured t q (factor e.M e.gen H J * order e.T e.p e.U d) :=
  ⟨(solve_spec hd t q).2.1.mp ok, (recover hd ok t q).physical (estimate hx hs hdp hw)
    (Nat.lt_of_lt_of_le (Nat.succ_pos _) (log_order _ _ _ hdp))⟩

#print axioms solve
#print axioms solve_spec
#print axioms history_of_device

end Instance
end CCV.HistoryVerifier
