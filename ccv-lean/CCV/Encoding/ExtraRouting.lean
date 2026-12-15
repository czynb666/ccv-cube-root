import CCV.Encoding.ExtraAddress
import CCV.Encoding.ExtraArchive
import CCV.Encoding.Tree

namespace CCV.Encoding.Extra.Named

open Words

variable {m w n s : Nat} {b : Data m w n} {d : Task m w n}

def first (m w n j : Nat) := address m w n (binary j) (lhs m w n j)
def second (m w n j : Nat) := address m w n (binary j) (rhs m w n j)
def query (m w n : Nat) := address m w n (col m w n 0) (col m w n 1)

theorem val_first (h : Reads b d) (j : Fin n) :
    val b.env (size m w n + 1) (first m w n j.val) = d.loc j.val (d.pair j).1 :=
  val_address h (val_binary _ (k := size m w n) (a := j.val) (fits (by omega)))
    (Nat.le_of_lt j.isLt) (h.2.2.2 j).1

theorem val_second (h : Reads b d) (j : Fin n) :
    val b.env (size m w n + 1) (second m w n j.val) = d.loc j.val (d.pair j).2 :=
  val_address h (val_binary _ (k := size m w n) (a := j.val) (fits (by omega)))
    (Nat.le_of_lt j.isLt) (h.2.2.2 j).2

theorem val_query (h : Reads b d) :
    val b.env (size m w n + 1) (query m w n) = d.loc d.time.val d.wire :=
  val_address h h.1 (Nat.le_of_lt_succ d.time.isLt) h.2.1

/-- Semantics of the mask and two parallel address words for one pair. -/
def row (m w n : Nat) (ρ : Nat → Bool) (j : Nat) : List Model.BGate :=
  if (active m w n j).eval ρ then
    [.cmp (val ρ (size m w n + 1) (first m w n j)) (val ρ (size m w n + 1) (second m w n j))]
  else []

theorem row_eq (h : Reads b d) (j : Fin n) :
    row m w n b.env j.val = Model.Named.emit (d.steps.take j.val) (d.pair j) := by
  rw [row, val_first h j, val_second h j, eval_active, (h.2.2.2 j).1, (h.2.2.2 j).2]
  simp [Model.Named.emit, Fin.val_inj, Task.loc]

/-- Concatenation interprets the masked outputs; no recurrence is used by the expressions. -/
def assemble (m w n : Nat) (ρ : Nat → Bool) : Nat → List Model.BGate
  | 0 => (List.ofFn (fun i : Fin w => val ρ (size m w n) (col m w n (2+i.val)))).map .input
  | j+1 => assemble m w n ρ j ++ row m w n ρ j

theorem assemble_take (h : Reads b d) {t : Nat} (ht : t ≤ n) :
    assemble m w n b.env t = Model.Named.compile d.source (d.steps.take t) := by
  induction t with
  | zero =>
    have eq : (fun i : Fin w => val b.env (size m w n) (col m w n (2+i.val))) = d.source :=
      funext h.2.2.1
    rw [assemble, eq]
    change _ = (List.ofFn d.source).map Model.BGate.input ++ []
    simp
  | succ t ih =>
    rw [assemble, ih (by omega), Task.take_succ d ht, Model.Named.compile_snoc]
    exact congrArg _ (row_eq h ⟨t, ht⟩)

theorem assemble_eq (h : Reads b d) : assemble m w n b.env n = d.gates := by
  rw [assemble_take h (Nat.le_refl n), List.take_of_length_le (by simp)]
  rfl

def routed (s : Nat) (b : Data m w n) : Option Bool :=
  if (accept m w n s).eval b.env then
    (Model.bRun b.input (assemble m w n b.env n)).bind fun a =>
      a.out (val b.env (size m w n + 1) (query m w n))
  else none

theorem routed_eq_answer (s : Nat) (b : Data m w n) : routed s b = answer s b := by
  rw [routed]
  split
  next yes =>
    obtain ⟨d, hd⟩ := (eval_accept b s).mp yes
    have h := (decode_iff.mp hd).1
    rw [assemble_eq h, val_query h]
    simp [answer, hd]
  next no =>
    cases h : decode s b with
    | none => simp [answer, h]
    | some d => exact False.elim (no ((eval_accept b s).mpr ⟨d, h⟩))

theorem routed_encode (x : Fin m → Bool) (d : Task m w n) (s : Nat) :
    routed s (encode x d) = if Model.Named.count d.steps ≤ s then
      some (Model.Named.run (fun i => x (d.src i)) (d.steps.take d.time.val) d.wire) else none := by
  rw [routed_eq_answer, answer_encode]

theorem route_depth (m w n s : Nat) :
    let k := size m w n
    let bound := 15*k + 14
    (accept m w n s).depth ≤ bound ∧ Shallow (k+1) (query m w n) bound ∧
    (∀ i, Shallow k (col m w n (2+i)) bound) ∧ ∀ j, (active m w n j).depth ≤ bound ∧
      Shallow (k+1) (first m w n j) bound ∧ Shallow (k+1) (second m w n j) bound := by
  refine ⟨Nat.le_trans (depth_accept m w n s) ?_, depth_address (col_depth m w n 0) (col_depth m w n 1),
    fun i => (col_depth m w n _).mono (Nat.zero_le _), fun j =>
      ⟨Nat.le_trans (depth_active m w n j) (by omega),
        depth_address (binary_depth j _) (col_depth m w n (left w j)),
        depth_address (binary_depth j _) (col_depth m w n (right w n j))⟩⟩
  have hp : 0 < size m w n := Nat.succ_pos _
  omega

/-- Per-bit syntax-tree bound, even before sharing. -/
theorem route_nodes {e : Expr} (he : e.depth ≤ 15 * size m w n + 14) :
    nodes e < (4 * (m+w+n+1)) ^ 15 := by
  have hb : 2 ^ (size m w n + 1) ≤ 4 * (m+w+n+1) := by
    rw [size, width, Nat.pow_succ, Nat.pow_succ]
    by_cases hz : m+w+n = 0
    · rw [hz]; decide
    · have := Nat.log2_self_le hz
      omega
  refine Nat.lt_of_lt_of_le (nodes_lt_pow_of_depth he) ?_
  rw [show 15 * size m w n + 14 + 1 = (size m w n + 1) * 15 by omega, Nat.pow_mul]
  exact Nat.pow_le_pow_left hb _

#print axioms assemble_eq
#print axioms routed_eq_answer
#print axioms routed_encode
#print axioms route_depth
#print axioms route_nodes

end CCV.Encoding.Extra.Named
