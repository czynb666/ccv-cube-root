import CCV.MixedKernel.Cost

namespace CCV.MixedKernel
open CCV.Sharing CCV.MixedSchedule CCV.MixedCoefficients
open CCV.MixedBridge (wordsIn precision)
open CCV.Slots.Mix (Node)

variable {n W k P j a : Nat} {hn : 3 ≤ k+1} {rs : List (Node (k+1))}
  {f : Tape P (k+1)} {v : Trace}

/-- Low bits first, scalar first. No basis words or fraction tape. -/
def cellTape (z : Fin n → BitVec W) : List Bool := List.ofFn fun x : Fin (n*W) =>
  let r := MixedSchedule.splitAt (u := n) (v := W) x
  (z r.1).getLsbD r.2.val

def cellWords (z : Fin (k+1) → BitVec W) : WordsIn k :=
  ((z 0).toInt,fun i => (z i.succ).toInt)

theorem cell_rep {z : Fin (k+1) → BitVec W}
    (h : Rep v (inputEnv (cellTape z)) ((k+1)*W) 0 ((k+1)*W) id Words.Expr.var) :
    WordsAt v (inputEnv (cellTape z)) ((k+1)*W) 0 W (wordsIn W id) (cellWords z) := by
  have word (i : Fin (k+1)) : SeriesDag.Z v (inputEnv (cellTape z)) ((k+1)*W) 0 W
      (wordsIn W id i) (z i).toInt := by
    refine ⟨fun j => .lit ((z i).getLsbD j), ?_, word_sval (fun _ _ => rfl)⟩
    intro j hj
    let r := pair i (⟨j,hj⟩ : Fin W)
    have bit := h r r.isLt
    refine ⟨bit.lt, bit.eval.trans ?_, bit.depth⟩
    change inputEnv (cellTape z) r.val = (z i).getLsbD j
    rw [inputEnv, cellTape, List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact r.isLt),
      List.getElem_ofFn]
    change (z (MixedSchedule.splitAt r).1).getLsbD (MixedSchedule.splitAt r).2.val = _
    rw [show MixedSchedule.splitAt r = (i,⟨j,hj⟩) from split_pair ..]
  exact ⟨word 0, fun i => word i.succ⟩

def oldCell (f : Tape P (k+1)) (a : Nat) : Cell P (k+1) :=
  if h : a < pad P then takeBank f ⟨a,h⟩ else fun _ => 0

theorem oldCell_words (f : Tape P (k+1)) (ha : a < pad P) :
    cellWords (oldCell f a) = MixedBridge.rowWords f a := by
  rw [oldCell, dite_eq_left ha]
  apply Prod.ext
  · exact (MixedBridge.words_at f ⟨a,ha⟩ 0).symm
  · exact funext fun i => (MixedBridge.words_at f ⟨a,ha⟩ i.succ).symm

def inputN (P k : Nat) := (k+1)*width P (k+1)
def program (P k : Nat) := stageB P k (wordsIn (width P (k+1)) id)
def graph (P k : Nat) := fromInputs (inputN P k) (program P k)
def outputs (P k : Nat) := (program P k (inputN P k)).out
def oldBits (f : Tape P (k+1)) (a : Nat) := cellTape (oldCell f a)

theorem oldBits_length (f : Tape P (k+1)) (a : Nat) :
    (oldBits f a).length = inputN P k := List.length_ofFn

theorem graph_size (P k : Nat) : (graph P k).inputs = inputN P k ∧
    (graph P k).size = inputN P k + stageN P k :=
  ⟨rfl,congrArg (inputN P k + ·) (stage_size P k _ (inputN P k))⟩

private theorem compile_table {m n d B : Nat} {xs : List Bool} {u : Build (Table k)}
    {p : FMat (k+1)} (h : Spec (dagTrace (fromInputs m u) xs) m u n (fun o =>
      TableAt (dagTrace (fromInputs m u) xs) (inputEnv xs) (m+n) (0+d) B o p)) :
    Mantissa.Built (inputsDag m) u n ∧ TableAt (dagTrace (fromInputs m u) xs) (inputEnv xs)
      (fromInputs m u).size d B (u m).out p := by
  rw [Nat.zero_add] at h
  obtain ⟨he,hSafe,hGate,hTable⟩ := compile_spec (d := inputsDag m) (x := xs) (p := u) h
  refine ⟨⟨he,hSafe,hGate⟩,?_⟩
  rw [show (fromInputs m u).size = m+n from he]
  exact hTable

theorem graph_correct (hp : rs.length ≤ pad P) (hs : AtStage hn P j rs (MixedSchedule.load f))
    (ha : a < rs.length) :
    Mantissa.Built (inputsDag (inputN P k)) (program P k) (stageN P k) ∧
      TableAt (dagTrace (graph P k) (oldBits f a)) (inputEnv (oldBits f a))
        (graph P k).size (stageD P k) (precision P k) (outputs P k) (parent f a) := by
  have hw := cell_rep (z := oldCell f a) (inputs_rep (inputN P k) (program P k) (oldBits f a))
  rw [oldCell_words f (Nat.lt_of_lt_of_le ha hp)] at hw
  exact compile_table (m := inputN P k) (n := stageN P k) (d := stageD P k)
    (B := precision P k) (xs := oldBits f a) (u := program P k) (p := parent f a)
    (stage_spec hp hs ha hw)

theorem graph_budget : ∃ e c, ∀ P k L, P ≤ L → k+1 ≤ L →
    (graph P k).size ≤ (L+2)^e ∧ stageD P k ≤ c * Replay.sizeBits L ^ 3 := by
  obtain ⟨e,c,h⟩ := stage_budget
  refine ⟨max 24 e + 1,c,?_⟩
  intro P k L hP hk
  obtain ⟨hg,hd⟩ := h P k L hP hk
  refine ⟨?_,hd⟩
  have h1 : k+1 ≤ coords P (k+1) := Nat.le_mul_of_pos_left _ (Nat.le_max_left 1 (17*P))
  have hi : inputN P k ≤ (L+2)^24 := Nat.le_trans (Nat.mul_le_mul_right _ h1)
    (Nat.le_trans (Nat.le_add_right _ 2) (Bounds.dimensions hP hk).bank.poly)
  have hu := Nat.le_trans hi (Nat.pow_le_pow_right (by omega) (Nat.le_max_left 24 e))
  have hv := Nat.le_trans hg (Nat.pow_le_pow_right (by omega) (Nat.le_max_right 24 e))
  rw [(graph_size P k).2, Nat.pow_succ]
  exact Nat.le_trans (Nat.add_le_add hu hv) (by rw [← Nat.mul_two]; exact Nat.mul_le_mul_left _ (by omega))

#print axioms cell_rep
#print axioms oldCell_words
#print axioms graph_size
#print axioms graph_correct
#print axioms graph_budget

end CCV.MixedKernel
