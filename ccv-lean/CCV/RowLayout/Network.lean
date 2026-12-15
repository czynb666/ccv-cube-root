import CCV.RowLayout.Sheet
import CCV.RowLayout.Start
import CCV.RowLayout.Rows
import CCV.RowLayout.Alias

namespace CCV.RowLayout
open Words Sharing Lift.Scalar Model

def display (w n m cap : Nat) (u : Table) : Table := fun i j =>
  if i < 11*n then rowBit start w n m u i (rowQuery (11*n) j)
  else if i < 11*n + 2*n then portExpr n u (i - 11*n) j
  else Encoding.accept w n m cap

/-- Stage 0 reads the description. The next H stages square the pointer
    relation. Stage H+1 resolves absolute row numbers, H+2 emits the fields. -/
def schedule (w n m cap : Nat) : Nat → Table
  | 0 => seed w n m
  | t+1 =>
    let u := prev w n m t
    if t < Encoding.height w n m then compose (2*n) u
    else if t = Encoding.height w n m then finish start w n m u
    else display w n m cap u

def steps (w n m : Nat) := Encoding.height w n m + 3
def plan (w n m cap : Nat) := sheet w n m (schedule w n m cap)
def dag (w n m cap : Nat) := (plan w n m cap).dag (steps w n m)
def depth (w n m : Nat) := steps w n m * (wide w n m + 1)
def gates (w n m : Nat) := steps w n m * (columns n * slots (wide w n m))

theorem schedule_depth (w n m cap t i j : Nat) : (schedule w n m cap t i j).depth ≤ wide w n m := by
  cases t with
  | zero =>
    exact Nat.le_trans (seed_depth w n m i j) (by unfold short wide; omega)
  | succ t =>
    have h : ∀ p r, (prev w n m t p r).depth ≤ 0 := fun _ _ => Nat.le_refl _
    simp only [schedule]
    split
    · exact compose_depth w n m t i j
    split
    · exact finish_depth start_law h w n m i j
    unfold display
    split
    · exact rowBit_depth start_law h w n m i _
    split
    · exact portExpr_depth h w n m _ _
    · exact Nat.le_trans (Encoding.depth_accept w n m cap) (by unfold wide; omega)

theorem plan_valid (w n m cap : Nat) : (plan w n m cap).Valid (steps w n m) :=
  sheet_valid (schedule_depth w n m cap) _

theorem resource (w n m cap : Nat) :
    (dag w n m cap).inputs = inputs w n m ∧
    (dag w n m cap).size = inputs w n m + gates w n m ∧
    ∀ u, u < (dag w n m cap).size → (dag w n m cap).depth u ≤ depth w n m :=
  ⟨rfl, rfl, fun _ hu => Layers.all_depth _ (plan_valid w n m cap) hu⟩

def stage (w n m cap : Nat) := state w n m (schedule w n m cap)

variable {w n m cap k i j : Nat} {ρ x : Env} {gs : List BGate}

theorem Raw.stage (a : Raw w n m ρ x gs) (cap t : Nat) :
    Raw w n m (RowLayout.stage w n m cap ρ t) x gs := a.state _ _

theorem jump_stage (a : Raw w n m ρ x gs) (cap : Nat) (hk : k ≤ Encoding.height w n m) :
    Hot (2*n) (stage w n m cap ρ (k+1)) (prev w n m k) (jump k (hop gs)) := by
  induction k with
  | zero =>
    intro p hp q hq
    have := (pitch_bounds n).1
    rw [prev, Expr.eval, stage, state_get _ _ _ _ _ (by unfold bands; omega) (by omega)]
    exact seed_eval (a.stage cap 0) _ hp _ hq
  | succ k ih =>
    have hh := compose_hot (closed_jump (hop_closed a) k) (ih (by omega))
    intro p hp q hq
    have := (pitch_bounds n).1
    rw [prev, Expr.eval, stage, state_get _ _ _ _ _ (by unfold bands; omega) (by omega)]
    simp only [schedule, ite_eq_left (show k < Encoding.height w n m from hk)]
    exact hh _ hp _ hq

theorem port_stage (a : Raw w n m ρ x gs) (cap : Nat) :
    Ports n (stage w n m cap ρ (Encoding.height w n m + 2))
      (prev w n m (Encoding.height w n m + 1)) (net x gs).ports.out := by
  have hh := finish_eval start_law (a.stage cap (Encoding.height w n m + 1))
    (jump_stage a cap (Nat.le_refl _))
  intro p hp r hr
  have := (pitch_bounds n).1
  rw [prev, Expr.eval, stage, state_get _ _ _ _ _ (by unfold bands; omega) (by omega)]
  simp only [schedule, Nat.lt_irrefl, ite_false, ite_true]
  exact hh _ hp _ hr

def output (w n m cap : Nat) (ρ : Env) (i j : Nat) :=
  stage w n m cap ρ (steps w n m) (reg w n m (Encoding.height w n m + 2) i j)

theorem output_eval (ρ : Env) (w m cap : Nat) (hi : i < bands n) (hj : j < pitch n) :
    output w n m cap ρ i j =
      (display w n m cap (prev w n m (Encoding.height w n m + 1)) i j).eval
        (stage w n m cap ρ (Encoding.height w n m + 2)) := by
  unfold output stage steps
  rw [state_get _ _ _ _ _ hi hj]
  simp only [schedule, Nat.not_succ_lt_self, Nat.succ_ne_self, ite_false]

theorem output_row (a : Raw w n m ρ x gs) (cap : Nat) (hi : i < 11*n) (hj : j < pitch n) :
    output w n m cap ρ i j = rowQuery (11*n) j (IntegerValue.program (net x gs).rows i) := by
  rw [output_eval _ _ _ _ (by unfold bands; omega) hj, display, ite_eq_left hi]
  exact rowBit_eval start_law (a.stage cap _) (port_stage a cap) hi _

theorem output_port (a : Raw w n m ρ x gs) (cap : Nat) (hp : i < 2*n) (hj : j < pitch n) :
    output w n m cap ρ (11*n+i) j = optionBit j ((net x gs).ports.out i) := by
  rw [output_eval _ _ _ _ (by unfold bands; omega) hj, display, ite_eq_right (by omega),
    ite_eq_left (by omega), Nat.add_sub_cancel_left]
  exact portExpr_eval (a.stage cap _) (port_stage a cap) hp _

theorem output_accept (w n m cap : Nat) (ρ x : Env) :
    output w n m cap ρ (11*n+2*n) 0 = true ↔
    ∃ gs, Encoding.decodeNet w n ρ = some gs ∧ Encoding.Inputs m gs ∧
      gs.countP BGate.isCmp ≤ cap ∧ ∃ s, bRun x gs = some s := by
  have := (pitch_bounds n).1
  rw [output_eval _ _ _ _ (by unfold bands; omega) (by omega), display, ite_eq_right (by omega),
    ite_eq_right (by omega), Encoding.eval_accept _ _ _ _ _ x]
  rw [Encoding.decodeNet_eq_of_bits (y := ρ) (x := stage w n m cap ρ (Encoding.height w n m+2))
    (fun _ hi => state_input _ _ _ (Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)))]

#print axioms plan_valid
#print axioms resource
#print axioms jump_stage
#print axioms port_stage
#print axioms output_row
#print axioms output_port
#print axioms output_accept

end CCV.RowLayout
