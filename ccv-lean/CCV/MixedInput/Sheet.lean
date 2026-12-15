import CCV.MixedInput.Input

namespace CCV.MixedInput
open Words Sharing Encoding.Extra.Mixed

/- At the final layer: two kinds, presence and 17*n address alternatives per
   port; n+1 fee rows, n+1 start rows and the validity flag; binary versions
   of all addresses and counts; consumption, liveness and operand routing.
   Earlier layers use the top left (2*n)-square. -/
def bands (n : Nat) := 10*n + 5
def pitch (n : Nat) := 17*n + 5
def width (n : Nat) := bands n * pitch n
def index (n i j : Nat) := i*pitch n + j
def base (m n N t : Nat) := inputs m n N + t*width n
def reg (m n N t i j : Nat) := base m n N t + index n i j
def prev (m n N t : Nat) : RowLayout.Table := fun i j => .var (reg m n N t i j)

/-- When n=0 the atom set has no field on tape. Only the dimension test then
    matters, so allocate no power of the uncharged field width. -/
def rounds (m n N : Nat) := if n = 0 then 0 else size m n N
def height (m n N : Nat) := if n = 0 then 0 else wide m n N + 1
def steps (m n N : Nat) := rounds m n N + 2
def latency (m n N : Nat) := steps m n N * (height m n N + 1)
def cost (m n N : Nat) := steps m n N * (width n * slots (height m n N))

abbrev Program := Nat → RowLayout.Table

def sheet (m n N : Nat) (F : Program) : Layers where
  inputs := inputs m n N
  width := width n
  height := height m n N
  body t u := Encoding.Circuit.clip (base m n N t) (F t (u / pitch n) (u % pitch n))

variable {m n N i j t : Nat} {F : Program}

theorem sheet_valid (hd : ∀ t i j, (F t i j).depth ≤ height m n N) :
    (sheet m n N F).Valid (steps m n N) := by
  intro t _ u _
  refine ⟨RowLayout.clip_refs _ _, ?_⟩
  simp only [sheet, Encoding.Circuit.clip_depth]
  exact hd _ _ _

def state (b : Data m n N) (F : Program) (t : Nat) : Env :=
  RowLayout.truncate (base m n N t) ((sheet m n N F).run b.env t)

theorem state_matches (b : Data m n N) (F : Program) (t : Nat) : Matches b (state b F t) := by
  intro i hi
  have h (k : Nat) : i < base m n N k := Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)
  rw [state, RowLayout.truncate, ite_eq_left (h t)]
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [Layers.run, ite_eq_left (show i < (sheet m n N F).count t from h t), ih]

theorem reg_lt (m N t : Nat) (hi : i < bands n) (hj : j < pitch n) :
    reg m n N t i j < base m n N (t+1) := by
  have h : index n i j < width n := lane_bound hi hj
  unfold reg base
  rw [Nat.succ_mul, ← Nat.add_assoc]
  exact Nat.add_lt_add_left h _

theorem state_get (b : Data m n N) (F : Program) (t : Nat) (hi : i < bands n) (hj : j < pitch n) :
    (prev m n N t i j).eval (state b F (t+1)) = (F t i j).eval (state b F t) := by
  have ge : ¬ reg m n N t i j < (sheet m n N F).count t := Nat.not_lt.mpr (Nat.le_add_right _ _)
  have sub : reg m n N t i j - (sheet m n N F).count t = index n i j := Nat.add_sub_cancel_left _ _
  obtain ⟨hl, hr⟩ := lane_unpack i hj
  rw [prev, Expr.eval, state, RowLayout.truncate, ite_eq_left (reg_lt m N t hi hj)]
  simp only [Layers.run, ite_eq_right ge, sub]
  change (Encoding.Circuit.clip (base m n N t) (F t ((i*pitch n+j)/pitch n)
    ((i*pitch n+j)%pitch n))).eval ((sheet m n N F).run b.env t) = _
  rw [hl, hr, RowLayout.clip_val]
  rfl

def pin (m n N i j : Nat) := root (inputs m n N +
    (rounds m n N + 1) * (width n * slots (height m n N)) +
    index n i j * slots (height m n N)) (height m n N)

theorem pin_correct (v : (sheet m n N F).Valid (steps m n N))
    (b : Data m n N) (hi : i < bands n) (hj : j < pitch n) :
    let C := (sheet m n N F).dag (steps m n N)
    pin m n N i j < C.size ∧ C.eval (List.ofFn b.bits) (pin m n N i j) =
      (F (rounds m n N + 1) i j).eval (state b F (rounds m n N + 1)) := by
  let A := sheet m n N F
  let t := rounds m n N + 1
  have h : reg m n N t i j < A.count (steps m n N) := reg_lt _ _ _ hi hj
  have eq : A.wire A.inputs id (reg m n N t i j) = pin m n N i j := A.wire_row _ _ _ _
  obtain ⟨hl, hv, _⟩ := A.correct v (List.ofFn b.bits) h
  rw [eq] at hl hv
  refine ⟨hl, ?_⟩
  rw [← state_get b F _ hi hj, prev, Expr.eval, state, RowLayout.truncate,
    ite_eq_left (reg_lt m N _ hi hj)]
  rw [input_eq] at hv
  exact hv

#print axioms state_matches
#print axioms state_get
#print axioms pin_correct

end CCV.MixedInput
