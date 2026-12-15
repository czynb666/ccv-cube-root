import CCV.MixedDigits.Depth
import CCV.MixedDigits.SourcePort
import CCV.MixedRoots.Front
import CCV.MixedRoots.CoeffKernel

namespace CCV.MixedDigits.Shape
open IndexExpr Form
open MixedRoots.Coeff (neg mul plus)
open MixedRoots.Shape (precision variables)
variable {v : Nat}

theorem limit_eq (n j h : Nat) : Term.limit n j h + 1 = (n+4*j+1)*(n+2)^h := by
  induction h with
  | zero => simp [Term.limit]
  | succ h ih =>
    rw [Term.limit, Nat.pow_succ, ← Nat.mul_assoc, ← ih, Nat.mul_add, Nat.mul_two]
    omega

def power (x : Form v) (h : Nat) : Form v :=
  ⟨x.term.powC h, fun z s => (x.val z s)^h, by
    intro z s; rw [Expr.eval_powC, x.spec]⟩

def limit (n j : Form v) (h : Nat) : Form v :=
  named (fun z s => Term.limit (n.val z s) (j.val z s) h)
    ((n+4*j+1)*power (n+2) h - 1) (by
      intro z s
      change (n.val z s+4*j.val z s+1)*(n.val z s+2)^h - 1 = _
      rw [← limit_eq, Nat.add_sub_cancel])

def workspace (P k j : Form v) : Form v :=
  named (fun z s => work (P.val z s) (k.val z s) (j.val z s)) (precision P k + limit (k+1) j levels)

def bank (W j : Form v) : Form v :=
  let p := Scale.footprint j + (W+2)
  named (fun z s => bankN (W.val z s) (j.val z s))
    (2 + ((W+2) + ((W+2) + (p + p)))) (by
      intro z s
      simp only [bankN, MixedCoefficients.Ports.scaleN, MixedCoefficients.Ports.powerN,
        Sharing.lowN_eq]
      rfl)

def op (W n : Form v) : Form v :=
  named (fun z s => Term.opN (W.val z s) (n.val z s))
    (neg W + plus W + mul W + ((Level.ceil n).span-1)*plus W)

def allocation (W n : Form v) : Nat → Form v
  | 0 => 0
  | h+1 => n * allocation W n h + op W n

theorem allocation_eq (W n : Form v) (h z : Nat) (s : Registers.Bank v) :
    (allocation W n h).val z s = Term.cost (W.val z s) (n.val z s) h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    change n.val z s * (allocation W n h).val z s + Term.opN (W.val z s) (n.val z s) = _
    rw [ih, Term.cost]

def count (m P n : Form v) : Form v :=
  named (fun z s => Dictionary.count (m.val z s) (P.val z s) (n.val z s))
    (power (17 + (Level.bits (15+m+2*P+n)).span + (Level.bits (17*P+1)).span) 12)

def jobs (m P k W : Form v) : Form v :=
  let lane := named (fun z s => Term.cost (W.val z s) (k.val z s + 1) levels)
    (allocation W (k+1) levels) (allocation_eq W (k+1) levels)
  named (fun z s => jobsN (m.val z s) (P.val z s) (k.val z s) (W.val z s))
    (count m P (k+1) * lane)

def field (m P k W : Form v) : Form v :=
  let word := (precision P k + 2) * MixedRoots.Front.patchSlots m P (k+1)
  named (fun z s => fieldN (m.val z s) (P.val z s) (k.val z s) (W.val z s))
    (jobs m P k W + (word + word))

def base (m P k : Form v) := MixedRoots.Front.inputs m P (k+1) + MixedRoots.Front.cost m P (k+1)

def size (m P k j : Form v) : Form v :=
  let W := workspace P k j
  let V := variables P (k+1)
  let tbl := 2 + V*((V+1)*field m P k W)
  named (fun z s => MixedInput.inputs (m.val z s) (P.val z s) (k.val z s + 1) +
    totalN (m.val z s) (P.val z s) (k.val z s) (j.val z s))
    (base m P k + MixedRoots.Front.onZero P 2 (bank W j + tbl)) (by
      intro z s; unfold totalN; rw [← Nat.add_assoc]; rfl)

theorem eval_workspace (P k j : Form v) (z : Nat) (s : Registers.Bank v) :
    (workspace P k j).term.eval z s = work (P.val z s) (k.val z s) (j.val z s) :=
  (workspace P k j).spec z s

theorem eval_size (m P k j : Form v) (z : Nat) (s : Registers.Bank v) :
    (size m P k j).term.eval z s = (graph (m.val z s) (P.val z s) (k.val z s) (j.val z s)).size :=
  ((size m P k j).spec z s).trans (graph_size ..).symm

#print axioms limit_eq
#print axioms eval_workspace
#print axioms eval_size
end CCV.MixedDigits.Shape
