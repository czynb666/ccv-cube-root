import CCV.MixedCursor.Fields
import CCV.FullGraph.Producer

namespace CCV.MixedCursor
open BuildCursor IndexExpr

variable {z i : Nat} {panel : Panel} {Q : RowLayout.Grid}

private def blank : Plan Fraction :=
  chain (literal false) fun lo => chain (literal true) fun hi =>
  skip ⟨lo.wk,.iteLt (.var 0) 1 hi.wk lo.wk⟩

private theorem blank_models (z i : Nat) :
    Models z i (FractionOK z i) blank MixedStatic.zeroPortB := by
  unfold blank MixedStatic.zeroPortB
  apply (literal_models z i false).chain
  intro lo L hl
  apply (literal_models z i true).chain
  intro hi H hh
  refine skip_models ⟨hl.broadcast,?_⟩
  intro t
  change (if t < 1 then wireVal z i hi.wk t else wireVal z i lo.wk t) = (if t = 0 then H else L)
  rw [hh.broadcast t,hl.broadcast t]
  cases t <;> rfl

def vacant := chain blank fun x => skip (Sys.mk (fun _ => x) (fun _ _ => x) (fun _ _ _ => x))

theorem vacant_models (z i : Nat) : Models z i (PortsOK z i) vacant MixedStatic.emptyTableB := by
  unfold vacant MixedStatic.emptyTableB
  exact (blank_models z i).chain fun _ _ hx => skip_models
    ⟨fun _ => hx,fun _ _ => hx,fun _ _ _ => hx⟩

def array (n N : E) (f : E → E → Plan Fraction) : Plan (Sys Fraction) :=
  chain blank fun x =>
  chain (tabulate n ((n+1)*N) fun p => tabulate (n+1) N (f p)) fun r =>
  skip ⟨fun p => r p 0,fun p j => r p (j+1),fun _ _ _ => x⟩

private theorem array_models {n N : E} {f : E → E → Plan Fraction}
    {F : Nat → MixedStatic.Field → Sharing.Build MixedClear.Port} {d : Nat}
    (hf : ∀ p r, Models z i (FractionOK z i) (f p r) (F (val z i p) (MixedStatic.column (val z i r))))
    (hs : ∀ p r b, (F p r b).size = d) (he : val z i N = d) :
    Models z i (PortsOK z i) (array n N f) (MixedStatic.tableB (val z i n) d F) := by
  unfold array MixedStatic.tableB
  rw [← he]
  refine (blank_models z i).chain fun _ _ hx => ?_
  refine Models.chain (R := Table z i (Table z i (FractionOK z i))) ?_ ?_
  · refine tabulate_models (n := (n+1)*N) (fun p => ?_) (fun _ _ _ => rfl)
    exact tabulate_models (k := n+1) (n := N) (hf p) (fun _ _ _ => (hs ..).trans he.symm)
  · intro r R h
    exact skip_models ⟨fun p => h p 0,fun p j => h p (j+1),fun _ _ _ => hx⟩

variable (L : Lookup) (D : Emitter)

def table (m P k j W : E) (y : Panel) : Plan (Sys Fraction) :=
  let n := (MixedRoots.Shape.variables (.ofExpr P) (.ofExpr (k+1))).term
  let N := (MixedDigits.Shape.field (.ofExpr m) (.ofExpr P) (.ofExpr k) (.ofExpr W)).term
  chain (MixedDigits.Scale.bankPlan W (k+1) j) fun a => array n N (field L D m P k W y a)

theorem table_models (m P k j W : E) (hn : 3 ≤ val z i k+1) (hy : PanelOK z i panel Q) :
    Models z i (PortsOK z i) (table L D m P k j W panel)
      (MixedDigits.bodyB (val z i m) (val z i P) (val z i k) (val z i j) (val z i W) id Q) := by
  unfold table MixedDigits.bodyB
  refine (MixedDigits.Scale.bank_models W (k+1) j z i).chain fun a A ha => ?_
  let n := (MixedRoots.Shape.variables (.ofExpr P) (.ofExpr (k+1))).term
  let N := (MixedDigits.Shape.field (.ofExpr m) (.ofExpr P) (.ofExpr k) (.ofExpr W)).term
  have h : val z i n = MixedSchedule.variables (val z i P) (val z i k+1) :=
    MixedRoots.Shape.eval_variables (.ofExpr P) (.ofExpr (k+1)) z (arg i)
  have hN : val z i N = MixedDigits.fieldN (val z i m) (val z i P) (val z i k) (val z i W) :=
    (MixedDigits.Shape.field (.ofExpr m) (.ofExpr P) (.ofExpr k) (.ofExpr W)).spec z (arg i)
  rw [← h]
  exact array_models (n := n) (N := N) (fun p r => field_models L D m P k W p r hn hy ha)
    (fun _ _ _ => rfl) hN

private def choose (P : E) (x y : Fraction) : Fraction :=
  ⟨switch P 1 x.num y.num,switch P 1 x.den y.den⟩

private def branch (P : E) (a b : Plan (Sys Fraction)) : Plan (Sys Fraction) := fun s =>
  let x := (a s).out
  let y := (b s).out
  ⟨.iteLt P 1 (a s).size (b s).size,
    ⟨fun t => choose P (x.u t) (y.u t),fun t r => choose P (x.A t r) (y.A t r),
      fun t r l => choose P (x.Q t r l) (y.Q t r l)⟩,
    fun q r => dispatch P 1 ((a s).emit q r) ((b s).emit q r)⟩

private theorem choose_ok (P : E) {x X y Y} (hx : FractionOK z i x X) (hy : FractionOK z i y Y) :
    FractionOK z i (choose P x y) (if val z i P = 0 then X else Y) := by
  have hn := switch_ok P 1 hx.num hy.num
  have hd := switch_ok P 1 hx.den hy.den
  simp only [show val z i 1 = 1 from rfl,Nat.lt_one_iff] at hn hd
  split <;> rename_i h <;> simp only [h,ite_true,ite_false] at hn hd <;> exact ⟨hn,hd⟩

private theorem branch_models (P : E) {a A b B} (ha : Models z i (PortsOK z i) a A)
    (hb : Models z i (PortsOK z i) b B) :
    Models z i (PortsOK z i) (branch P a b) (if val z i P = 0 then A else B) := by
  intro s
  have hu := fun t => choose_ok P ((ha s).out.u t) ((hb s).out.u t)
  have hl := fun t r => choose_ok P ((ha s).out.A t r) ((hb s).out.A t r)
  have hq := fun t r l => choose_ok P ((ha s).out.Q t r l) ((hb s).out.Q t r l)
  have he : val z i (.iteLt P 1 (a s).size (b s).size) =
      if val z i P = 0 then (A (val z i s)).size else (B (val z i s)).size := by
    change (if val z i P < 1 then val z i (a s).size else val z i (b s).size) = _
    simp only [Nat.lt_one_iff,(ha s).size,(hb s).size]
  by_cases h : val z i P = 0
  · simp only [h,ite_true] at hu hl hq he ⊢
    refine ⟨he,⟨hu,hl,hq⟩,fun q r hi hj => ?_⟩
    exact dispatch_spec (j := P) (n := 1) (fun _ => (ha s).gate q r hi hj)
      (fun bad => False.elim (Nat.not_succ_le_zero _ (h ▸ bad)))
  · simp only [h,ite_false] at hu hl hq he ⊢
    refine ⟨he,⟨hu,hl,hq⟩,fun q r hi hj => ?_⟩
    exact dispatch_spec (j := P) (n := 1) (fun bad => False.elim (h (Nat.lt_one_iff.mp bad)))
      (fun _ => (hb s).gate q r hi hj)

def static (m P k j : E) (y : Panel) : Plan (Sys Fraction) :=
  let W := (MixedDigits.Shape.workspace (.ofExpr P) (.ofExpr k) (.ofExpr j)).term
  branch P vacant (table L D m P k j W y)

theorem static_models (m P k j : E) (hn : 3 ≤ val z i k+1) (hy : PanelOK z i panel Q) :
    Models z i (PortsOK z i) (static L D m P k j panel)
      (MixedDigits.generate (val z i m) (val z i P) (val z i k) (val z i j) id Q) := by
  let W := (MixedDigits.Shape.workspace (.ofExpr P) (.ofExpr k) (.ofExpr j)).term
  have h := table_models L D m P k j W hn hy
  have he : val z i W = MixedDigits.work (val z i P) (val z i k) (val z i j) :=
    MixedDigits.Shape.eval_workspace (.ofExpr P) (.ofExpr k) (.ofExpr j) z (arg i)
  rw [he] at h
  exact branch_models P (vacant_models z i) h

def reserve {α : Type} (N : E) (a : Plan α) : Plan α := fun b =>
  let d := a b
  ⟨N,d.out,fun j r => dispatch j d.size (d.emit j r) (flat (.lit false) r)⟩

theorem reserve_models {α β : Type} {R : α → β → Prop} {a : Plan α} {p : Sharing.Build β}
    (N : E) (h : Models z i R a p) :
    Models z i R (reserve N a) (FullGraph.reserve (val z i N) p) := by
  intro b
  refine ⟨rfl,(h b).out,?_⟩
  intro j r hi _
  change (dispatch j (a b).size _ _).Spec z i
    (if val z i j < (p (val z i b)).size then (p (val z i b)).gate (val z i j) else .lit false)
  apply dispatch_spec
  · intro he
    rw [(h b).size] at he
    rw [ite_eq_left he]
    exact (h b).gate j r hi he
  · intro he
    rw [(h b).size] at he
    rw [ite_eq_right (Nat.not_lt.mpr he)]
    exact flat_spec (.lit false) hi

#print axioms table_models
#print axioms static_models
#print axioms reserve_models

end CCV.MixedCursor
