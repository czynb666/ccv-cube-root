import CCV.MixedDag.Compile

namespace CCV.MixedDag
open Sharing Series SeriesDag MixedSeries

def inputWords (n : Nat) := n + n*n + n*n*n
def inputBits (n H : Nat) := inputWords n * (H+2)

def wordBus (w l : Nat) : Bus := fun j => l*w+j

/-- Row-major `u, A, Q`. All word and bit positions are independent of the data. -/
def channels (n H : Nat) : System Bus where
  u i := wordBus (H+2) i
  A i j := wordBus (H+2) (n + (i*n+j))
  Q i j k := wordBus (H+2) (n+n*n + ((i*n+j)*n+k))

def inputWord (n : Nat) (F : System Int) (l : Nat) : Int :=
  if l < n then F.u l else
  if l < n+n*n then F.A ((l-n)/n) ((l-n)%n) else
  let q := l-(n+n*n)
  F.Q (q/n/n) (q/n%n) (q%n)

/-- Little-endian two's complement. This constructs the input, not the gates. -/
def tape (n H : Nat) (F : System Int) : List Bool :=
  List.ofFn fun j : Fin (inputBits n H) =>
    (inputWord n F (j.val/(H+2)) % radix (H+2)).toNat.testBit (j.val%(H+2))

def program (m n H : Nat) := compactB m n H (channels n H)
def graph (m n H : Nat) := fromInputs (inputBits n H) (program m n H)
def outputs (m n H : Nat) := (program m n H (inputBits n H)).out

variable {m n H l w i j k : Nat} {v : Trace} {F : System Int} {t : Int}

theorem tape_length (n H : Nat) (F : System Int) : (tape n H F).length = inputBits n H :=
  List.length_ofFn

private theorem offsets (l : Nat) (hj : j < w) : (l*w+j)/w = l ∧ (l*w+j)%w = j := by
  rw [Nat.add_comm, Nat.mul_comm l w, Nat.add_mul_div_left _ _ (by omega : 0 < w),
    Nat.div_eq_of_lt hj, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj, Nat.zero_add]
  exact ⟨rfl,rfl⟩

private theorem fieldA (hi : i < n) (hj : j < n) : inputWord n F (n + (i*n+j)) = F.A i j := by
  have := lane_bound hi hj
  obtain ⟨hd,hr⟩ := offsets i hj
  rw [inputWord, ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left, hd, hr]

private theorem fieldQ (hj : j < n) (hk : k < n) :
    inputWord n F (n+n*n + ((i*n+j)*n+k)) = F.Q i j k := by
  obtain ⟨hd,hr⟩ := offsets (i*n+j) hk
  obtain ⟨hd',hr'⟩ := offsets i hj
  rw [inputWord, ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left]
  simp only [hd,hr,hd',hr']

private theorem tape_word (hp : Rep v (inputEnv (tape n H F)) (inputBits n H) 0
    (inputBits n H) id Words.Expr.var) (hl : l < inputWords n) (he : inputWord n F l = t)
    (ht : t.natAbs ≤ 2^H) :
    Z v (inputEnv (tape n H F)) (inputBits n H) 0 (H+2) (wordBus (H+2) l) t := by
  refine ⟨_, ?_, sval_literal _ (alu_fits (Nat.succ_pos _) (port_signed ht))⟩
  intro j hj
  have h := hp _ (lane_bound hl hj)
  refine ⟨h.lt, h.eval.trans ?_, h.depth⟩
  change inputEnv (tape n H F) (l*(H+2)+j) = (t % radix (H+2)).toNat.testBit j
  obtain ⟨hd,hr⟩ := offsets l hj
  rw [inputEnv, tape, List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact lane_bound hl hj),
    List.getElem_ofFn]
  simp only [hd,hr,he,Option.getD_some]

theorem tape_system (hf : SmallSystem n H F) (hp : Rep v (inputEnv (tape n H F))
    (inputBits n H) 0 (inputBits n H) id Words.Expr.var) :
    ZSystem v (inputEnv (tape n H F)) (inputBits n H) 0 (H+2) n (channels n H) F := by
  constructor
  · intro i hi
    exact tape_word (l := i) hp (by unfold inputWords; omega) (by rw [inputWord, ite_eq_left hi])
      (hf.u i hi)
  · intro i hi j hj
    have := lane_bound hi hj
    exact tape_word hp (by unfold inputWords; omega) (fieldA hi hj) (hf.A i hi j hj)
  · intro i hi j hj k hk
    have := lane_bound (lane_bound hi hj) hk
    exact tape_word hp (by unfold inputWords; omega) (fieldQ hj hk) (hf.Q i hi j hj k hk)

/-- One fixed circuit for all bounded systems of a given shape. -/
theorem tape_correct (h : Bounds m n H F) :
    Mantissa.Built (inputsDag (inputBits n H)) (program m n H) (solveN n H) ∧
    VecAt (graph m n H) (tape n H F) (solveD n H) (H+2) n (outputs m n H) (solve m n F) := by
  have z := tape_system h.inputs (inputs_rep (inputBits n H) (program m n H) (tape n H F))
  have s := compact_spec h z
  rw [Nat.zero_add] at s
  exact compile_lines (D := inputsDag (inputBits n H)) (f := program m n H) (xs := tape n H F) s

#print axioms tape_system
#print axioms tape_correct

end CCV.MixedDag
