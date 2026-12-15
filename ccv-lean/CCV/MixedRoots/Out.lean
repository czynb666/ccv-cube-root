import CCV.MixedRoots.Shape
import CCV.MixedOut.Build

namespace CCV.MixedRoots.Out
open IndexExpr Form MixedSchedule MixedOut Sharing

variable {v N : Nat}

private def routing (P N : Form v) : Form v :=
  let H := (Level.fixed 1).plus (.ceil (17*P))
  named (fun z s => Route.total (P.val z s) (N.val z s))
    (2*P * (N * (Shape.width P N * H.slots)))

private def work (P N : Form v) (k : Nat) : Form v :=
  named (fun z s => Readout.work (P.val z s) (N.val z s) k)
    (const (2^k) * (Shape.width P N + N.rounds + 5))

private def height (P N : Form v) : Level v := .ceil (work P N 8 + N)

private def step (P N : Form v) (k : Nat) : Form v :=
  let H := height P N
  let t := Level.ceil N
  let w := work P N k
  let u := work P N (k+1)
  let product := 2*w * (1+2*w) + Sizes.tree H H (2*w)
  named (fun z s => stepN (P.val z s) (N.val z s) k)
    (Sizes.add H u + Sizes.sub H u + product + Sizes.tree H t (w + t.h))

/-- The recursion is unrolled at construction time, up to the fixed test level 7. -/
private def word (P N : Form v) : Nat → Form v
  | 0 => work P N 0
  | k+1 => (N+2) * word P N k + step P N k

private theorem checks_eq (P N : Nat) :
    (N+1) * (2 * (2 * wordN P N 7 + slots (2*Readout.height P N+5))) + slots 1 =
      checksN P N := by
  rw [Nat.two_mul (wordN P N 7), Nat.add_assoc]
  change (N+1) * (2 * cmpN P N) + slots 1 = _
  rw [Nat.succ_mul, Nat.two_mul, Nat.mul_add, checksN]
  omega

private def checks (P N : Form v) : Form v :=
  let cmp := 2 * word P N 7 + Sizes.borrow (height P N)
  named (fun z s => checksN (P.val z s) (N.val z s))
    ((N+1) * (2*cmp) + (Level.fixed 1).slots) (fun z s => checks_eq (P.val z s) (N.val z s))

private def block (N : Form v) : Form v :=
  named (fun z s => slots (rowH (N.val z s))) (((Level.ceil N).twice.plus (.fixed 8)).slots)

def total (P N : Form v) : Form v :=
  named (fun z s => totalN (P.val z s) (N.val z s))
    (routing P N + 2*P * (checks P N + (N+7) * block N))

/-- `z` is the start of `outputB`, before the routing fragment. -/
def addr (P N z i col : Nat) : Nat :=
  root (z + Route.total P N + i * (checksN P N + rowN N) + checksN P N +
    col * slots (rowH N)) (rowH N)

private theorem addr_eq (P N z i col : Nat) :
    z + Route.total P N + (i+1) * checksN P N + ((i*(N+7)+col+1) * slots (rowH N) - 1) =
      addr P N z i col := by
  rw [addr, root, rowN, Nat.succ_mul i, Nat.succ_mul (i*(N+7)+col),
    Nat.add_sub_assoc (slots_pos _), Nat.add_mul, Nat.mul_assoc i, Nat.mul_add i]
  omega

/-- Count complete check banks and decoder blocks through the requested root.
    Each cost expression occurs just once in the compiled term. -/
def cell (P N z i col : Form v) : Form v :=
  named (fun n s => addr (P.val n s) (N.val n s) (z.val n s) (i.val n s) (col.val n s))
    (z + routing P N + (i+1) * checks P N + ((i*(N+7)+col+1) * block N - 1))
    (fun n s => addr_eq (P.val n s) (N.val n s) (z.val n s) (i.val n s) (col.val n s))

theorem eval_total (P N : Form v) (n : Nat) (s : Registers.Bank v) :
    (total P N).term.eval n s = totalN (P.val n s) (N.val n s) := (total P N).spec n s

theorem eval_cell (P N z i col : Form v) (n : Nat) (s : Registers.Bank v) :
    (cell P N z i col).term.eval n s =
      addr (P.val n s) (N.val n s) (z.val n s) (i.val n s) (col.val n s) :=
  (cell P N z i col).spec n s

theorem le_addr (P N z i col : Nat) : z ≤ addr P N z i col := by
  unfold addr root
  omega

theorem addr_lt {P i col : Nat} (z : Nat) (hi : i < 2*P) (hc : col < N+7) :
    addr P N z i col < z + totalN P N := by
  have hr := Nat.mul_le_mul_right (checksN P N + rowN N) hi
  have hb := Nat.mul_le_mul_right (slots (rowH N)) hc
  rw [Nat.succ_mul] at hr hb
  unfold addr totalN
  apply Nat.lt_of_lt_of_le (root_lt ..)
  unfold rowN at hr ⊢
  omega

def kindCol : Option Model.Kind → Nat
  | none => 0
  | some .bit => 1
  | some .plane => 2

def valueCol : Option (Model.Val N) → Nat
  | none => 0
  | some (.bit false) => 3
  | some (.bit true) => 4
  | some (.plane .bot) => 5
  | some (.plane .top) => 6
  | some (.plane (.atom i)) => i.val+7

theorem kindCol_lt (N : Nat) (k : Option Model.Kind) : kindCol k < N+7 := by
  rcases k with _ | (_ | _) <;> simp only [kindCol] <;> omega

theorem valueCol_lt (w : Option (Model.Val N)) : valueCol w < N+7 := by
  rcases w with _ | ((_ | _) | (_ | i | _)) <;> simp only [valueCol] <;> omega

variable (P a : Nat) (panel : RowLayout.Grid) (src : Bus) (z i : Nat)

private theorem output_row :
    (outputB P a panel src z).out.row i =
      (portB P a panel (Route.allB P (a+1) panel src z).out i
        (z + Route.total P (a+1) + i * (checksN P (a+1) + rowN (a+1)))).out := rfl

theorem kind_addr (k : Option Model.Kind) :
    ((outputB P a panel src z).out.row i).kind k = addr P (a+1) z i (kindCol k) := by
  rw [output_row]
  simp only [portB, seqB, checks_size emit_size]
  rcases k with _ | (_ | _) <;> rfl

theorem value_addr (w : Option (Model.Val (a+1))) :
    ((outputB P a panel src z).out.row i).value w = addr P (a+1) z i (valueCol w) := by
  rw [output_row]
  simp only [portB, seqB, checks_size emit_size]
  rcases w with _ | ((_ | _) | (_ | j | _)) <;> rfl

#print axioms eval_total
#print axioms eval_cell
#print axioms le_addr
#print axioms addr_lt
#print axioms kindCol_lt
#print axioms valueCol_lt
#print axioms kind_addr
#print axioms value_addr

end CCV.MixedRoots.Out
