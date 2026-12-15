import CCV.Model.Main
import CCV.Capacity.Choose
import CCV.Defect.Evaluator

namespace CCV.BooleanValue

open Model Lift Lift.Scalar

def translated : Row lang → Defect.Gate
  | .src b => .src b
  | .un _ i => .recip i
  | .bin _ i j => .avg i j (1/2)

def circuit (rs : List (Row lang)) : Defect.Net := fun i =>
  ((rs[i]?).map translated).getD (.src false)

variable {rs : List (Row lang)} {i : Nat} {r : Row lang}

theorem gate_eq (e : rs[i]? = some r) : circuit rs i = translated r := by
  simp [circuit, e]

theorem ordered (ht : Topo rs) : Defect.Ordered (circuit rs) rs.length := by
  intro j hj
  have e := List.getElem?_eq_getElem hj
  rw [gate_eq e]
  have h := ht j _ e
  generalize rs[j] = row at h ⊢
  cases row with
  | src => trivial
  | un _ a => exact h a (by simp [Row.refs])
  | bin _ a b => exact ⟨h a (by simp [Row.refs]), h b (by simp [Row.refs]),
      by decide +kernel, by decide +kernel⟩

private theorem source_val (h : Nat) (b : Bool) :
    Defect.factor b ^ h = (source (PosRat.scale h) b).val := by
  cases b with
  | true => rfl
  | false =>
    rw [Defect.factor_false, Rat.div_def, Rat.one_mul]
    rfl

private theorem mean_val (u v : PosRat) :
    Defect.mix (1/2) u.val v.val = (mean u v).val := by
  change 1/2 * u.val + (1-1/2) * v.val = (1 + 1 : Rat)⁻¹ * (u.val + v.val)
  rw [Rat.mul_add, show (1 - 1/2 : Rat) = 1/2 by decide +kernel,
    show (1 + 1 : Rat)⁻¹ = 1/2 by decide +kernel]

/-- The two independent exact semantics agree row by row, including shared parents. -/
theorem exact_eq (ht : Topo rs) (h : Nat) (hi : i < rs.length) :
    ∀ X, read (alg (PosRat.scale h)) rs i = some X →
      Defect.exactAt (circuit rs) h rs.length i = X.val := by
  apply ht.row_induction (P := fun j => ∀ X, read (alg (PosRat.scale h)) rs j = some X →
      Defect.exactAt (circuit rs) h rs.length j = X.val) hi
  intro k row e ih X hx
  have hk := (List.getElem?_eq_some_iff.mp e).1
  rw [Defect.exact_step (ordered ht) h hk, gate_eq e]
  rw [read_eq _ ht e] at hx
  have parent (a : Nat) (ha : a ∈ row.refs) :=
    read_some (alg (PosRat.scale h)) ht (Nat.lt_trans (ht k row e a ha) hk)
  cases row with
  | src b =>
    cases Option.some.inj hx
    exact source_val h b
  | un t a =>
    have ha : a ∈ (Row.un (l := lang) t a).refs := by simp [Row.refs]
    obtain ⟨A,hA⟩ := parent a ha
    rw [Row.eval, hA, Option.map_some] at hx
    cases Option.some.inj hx
    rw [translated, Defect.Gate.value, ih a ha A hA, Rat.div_def, Rat.one_mul]
    rfl
  | bin t a b =>
    have ha : a ∈ (Row.bin (l := lang) t a b).refs := by simp [Row.refs]
    have hb : b ∈ (Row.bin (l := lang) t a b).refs := by simp [Row.refs]
    obtain ⟨A,hA⟩ := parent a ha
    obtain ⟨B,hB⟩ := parent b hb
    simp only [Row.eval, hA, hB, Option.bind_some, Option.map_some] at hx
    cases Option.some.inj hx
    rw [translated, Defect.Gate.value, ih a ha A hA, ih b hb B hB]
    exact mean_val A B

def rounds (cap : Nat) := 4096 * Capacity.blocks cap

/-- The executed calculation uses only the arithmetic row list and the prescribed cap. -/
def ports (cap : Nat) (x : Nat → Bool) (gs : List BGate) (p : Nat) : Option Bool :=
  let a := net x gs
  (a.ports.out p).map fun v => decide (1 < Defect.approx (circuit a.rows) a.rows.length (rounds cap) v)

variable {cap : Nat} {x : Nat → Bool} {gs : List BGate} {s : Store Bool}

theorem ports_correct (hr : bRun x gs = some s) (hc : gs.countP BGate.isCmp ≤ cap) :
    ports cap x gs = s.out := by
  funext p
  have ht := (wiring hr).1
  unfold ports
  cases hp : s.out p with
  | none =>
    obtain ⟨_,cert,_⟩ := history (PosRat.scale (rounds cap)) hr
    have hempty : (net x gs).ports.out p = none := (cert.vacant hp).1
    simp only [hempty, Option.map_none]
  | some b =>
    obtain ⟨v,X,addr,hv,hX,gap⟩ := Capacity.boolean_separation (Capacity.blocks_pos cap)
      (Nat.le_of_lt (Capacity.blocks_spec cap).1) hr hc hp
    simp only [addr, Option.map_some, Option.some.injEq]
    apply Defect.scalar_readout (ordered ht) (rounds cap) hv
    rw [exact_eq ht (rounds cap) hv X hX, Rat.div_def, Rat.one_mul]
    exact gap

def solve (cap : Nat) (x : Nat → Bool) (gs : List BGate) : Option (Nat → Option Bool) :=
  if gs.countP BGate.isCmp ≤ cap then
    (check (gs.map (BGate.embed 3))).map fun _ => ports cap x gs
  else none

theorem solve_eq (cap : Nat) (x : Nat → Bool) (gs : List BGate) :
    solve cap x gs = if gs.countP BGate.isCmp ≤ cap then (bRun x gs).map Store.out else none := by
  rw [solve, check_eq_map_run x, run_embed]
  split
  · next hc =>
    cases hr : bRun x gs with
    | none => rfl
    | some s => exact congrArg some (ports_correct hr hc)
  · rfl

variable {w : Nat}

def named (cap : Nat) (v : Fin w → Bool) (cs : List (Fin w × Fin w)) (q : Nat × Fin w) :=
  (solve cap (Named.assignment v) (Named.compile Fin.val cs)).bind fun out => out (Named.address cs q)

theorem named_correct (cap : Nat) (v : Fin w → Bool) (cs : List (Fin w × Fin w))
    (q : Nat × Fin w) :
    named cap v cs q = if Named.count cs ≤ cap then some (Named.answer v cs q) else none := by
  obtain ⟨s, hs, _⟩ := Named.simulate (Named.assignment v) Fin.val cs
  rw [named, solve_eq, Named.compile_count, hs]
  split
  · have hv : (fun i : Fin w => Named.assignment v i.val) = v := by funext i; simp [Named.assignment]
    change s.out (Named.port (cs.take q.1) q.2) = some (Named.run v (cs.take q.1) q.2)
    rw [Named.query hs, hv]
  · rfl

#print axioms exact_eq
#print axioms ports_correct
#print axioms solve_eq
#print axioms named_correct

end CCV.BooleanValue
