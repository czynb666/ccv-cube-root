import CCV.RowLayout.Format
import CCV.Sharing.Poly

namespace CCV.RowLayout
open Sharing Words

def bands (n : Nat) := 11*n + 2*n + 1
def columns (n : Nat) := bands n * pitch n
def offset (w n m t : Nat) := inputs w n m + t * columns n
def index (n i j : Nat) := i * pitch n + j
def reg (w n m t i j : Nat) := offset w n m t + index n i j
def prev (w n m t : Nat) : Table := fun i j => .var (reg w n m t i j)

def truncate (b : Nat) (v : Env) : Env := fun i => if i < b then v i else false

theorem clip_refs (b : Nat) (e : Expr) : Refs b (Encoding.Circuit.clip b e) := by
  induction e with
  | var i =>
    rw [Encoding.Circuit.clip]
    split
    · assumption
    · trivial
  | _ => simp_all only [Encoding.Circuit.clip, Refs, and_self]

theorem clip_val (b : Nat) (v : Env) (e : Expr) :
    (Encoding.Circuit.clip b e).eval v = e.eval (truncate b v) := by
  induction e with
  | var i =>
    rw [Encoding.Circuit.clip, Expr.eval, truncate]
    split <;> rfl
  | _ => simp_all only [Encoding.Circuit.clip, Expr.eval]

/-- Each logical entry receives its own complete patch of gates. The
    clipping bound is the end of the previous layer, including at t = 0. -/
def sheet (w n m : Nat) (F : Nat → Table) : Layers where
  inputs := inputs w n m
  width := columns n
  height := wide w n m
  body t u := Encoding.Circuit.clip (offset w n m t) (F t (u / pitch n) (u % pitch n))

variable {w n m i j k t : Nat} {ρ x : Env} {gs : List Model.BGate}
  {F : Nat → Table}

theorem sheet_valid (hd : ∀ t i j, (F t i j).depth ≤ wide w n m) (k : Nat) :
    (sheet w n m F).Valid k := by
  intro t _ u _
  refine ⟨clip_refs _ _, ?_⟩
  simp only [sheet, Encoding.Circuit.clip_depth]
  exact hd _ _ _

def state (w n m : Nat) (F : Nat → Table) (ρ : Env) (t : Nat) :=
  truncate (offset w n m t) ((sheet w n m F).run ρ t)

theorem state_input (F : Nat → Table) (ρ : Env) (t : Nat) (hi : i < inputs w n m) :
    state w n m F ρ t i = ρ i := by
  have h (s : Nat) : i < offset w n m s := Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)
  rw [state, truncate, ite_eq_left (h t)]
  induction t with
  | zero => rfl
  | succ t ih => simp only [Layers.run, ite_eq_left (show i < (sheet w n m F).count t from h t), ih]

theorem Raw.state (a : Raw w n m ρ x gs) (F : Nat → Table) (t : Nat) :
    Raw w n m (RowLayout.state w n m F ρ t) x gs :=
  a.replace fun _ hi => state_input F ρ t hi

theorem reg_lt (w m t : Nat) (hi : i < bands n) (hj : j < pitch n) :
    reg w n m t i j < offset w n m (t+1) := by
  have hz : index n i j < columns n := lane_bound hi hj
  unfold reg offset
  rw [Nat.succ_mul, ← Nat.add_assoc]
  exact Nat.add_lt_add_left hz _

theorem state_get (F : Nat → Table) (ρ : Env) (w m t : Nat) (hi : i < bands n)
    (hj : j < pitch n) : state w n m F ρ (t+1) (reg w n m t i j) =
      (F t i j).eval (state w n m F ρ t) := by
  have he : ¬ reg w n m t i j < (sheet w n m F).count t := Nat.not_lt.mpr (Nat.le_add_right _ _)
  have hs : reg w n m t i j - (sheet w n m F).count t = index n i j := Nat.add_sub_cancel_left _ _
  obtain ⟨hl, hr⟩ := lane_unpack i hj
  rw [state, truncate, ite_eq_left (reg_lt w m t hi hj)]
  simp only [Layers.run, ite_eq_right he, hs]
  change (Encoding.Circuit.clip (offset w n m t) (F t ((i*pitch n+j)/pitch n)
    ((i*pitch n+j)%pitch n))).eval ((sheet w n m F).run ρ t) = _
  rw [hl, hr, clip_val]
  rfl

theorem pitch_bounds (n : Nat) :
    11*n < pitch n ∧ 1 + Series.rounds (11*n) < pitch n ∧
    SeriesDag.stride (11*n) ≤ pitch n := by
  unfold pitch SeriesDag.stride SeriesDag.Layout.signals
  omega

def compose (N : Nat) (u : Table) : Table := fun p q =>
  Encoding.anyTree N fun r => .and (u p r) (u r q)

theorem compose_depth (w n m t p q : Nat) :
    (compose (2*n) (prev w n m t) p q).depth ≤ wide w n m := by
  have hn := Encoding.height_spec w n m
  refine Nat.le_trans (Encoding.depth_anyTree_of_le (d := 1)
    (show 2*n ≤ 2 ^ Encoding.height w n m by omega) ?_) (by unfold wide; omega)
  exact fun _ _ => Nat.le_refl _

theorem compose_hot {N : Nat} {f : Nat → Nat} {u : Table}
    (hf : Closed N f) (hu : Hot N ρ u f) : Hot N ρ (compose N u) (fun i => f (f i)) := by
  intro p hp q hq
  simp only [compose, Encoding.eval_anyTree, Expr.eval, Bool.and_eq_true]
  constructor
  · rintro ⟨r, hr, h₁, h₂⟩
    rw [(hu _ hp _ hr).mp h₁]
    exact (hu _ hr _ hq).mp h₂
  · intro e
    exact ⟨_, hf p hp, (hu _ hp _ (hf p hp)).mpr rfl, (hu _ (hf p hp) _ hq).mpr e⟩

theorem closed_jump {N : Nat} {f : Nat → Nat} (hf : Closed N f) (k : Nat) :
    Closed N (jump k f) := by
  induction k with
  | zero => exact hf
  | succ _ ih => exact fun i hi => ih _ (ih i hi)

#print axioms sheet_valid
#print axioms state_get
#print axioms compose_hot

end CCV.RowLayout
