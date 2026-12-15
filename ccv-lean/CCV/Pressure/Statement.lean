import CCV.Pressure.Compile
import CCV.Pressure.Transport
import CCV.Pressure.Small
import CCV.Pressure.Matrix
import CCV.Model.BoolEmbed

namespace CCV.Pressure

open Model

def planeGate (N : Nat) : BGate → Gate N
  | .input _ => .load .top
  | .cmp a b => .meetJoin a b
  | b => b.embed N

def planeGates (N d : Nat) := (gates d).map (planeGate N)

def isMeetJoin {N : Nat} : Gate N → Bool
  | .meetJoin .. => true
  | _ => false

theorem plane_count (N d : Nat) : (planeGates N d).countP isMeetJoin = size d := by
  rw [planeGates, List.countP_map,
    show isMeetJoin ∘ planeGate N = BGate.isCmp by funext b; cases b <;> rfl, gates_count]

theorem plane_execution (N d : Nat) :
    ∃ t : Store (Val N), Model.run (fun _ => true) (planeGates N d) = some t ∧
      t.time = width d + size d ∧ t.used.Nodup ∧ t.out (port d) = some (.plane .top) := by
  have law : Realizes (Matrix.plane N) .top (mixed N (fun _ => true)) (planeGate N) Val.plane := by
    refine ⟨fun b => by cases b <;> rfl, fun _ _ => rfl, ?_⟩
    intro a b v x y hx hy
    simp [planeGate, mixed, Gate.eval, Matrix.plane, hx, hy]
  obtain ⟨t,ht,ho⟩ := law.simulate _ (distinct d)
  have hv := ho (target d)
  rw [Matrix.all_top] at hv
  exact ⟨t,run_iff_trace.mpr ht,by rw [ht.time, List.length_map]; exact gates_length d,
    ht.valid.linear,hv⟩

def readPort {A : Type} (d : Nat) (g : Ops A) (r : A) :=
  ((arithmetic g r).exec (gates d)).bind (fun t => t.out (port d))

theorem readPort_eq {A : Type} (d : Nat) (g : Ops A) (r : A) :
    readPort d g r = some (exactValue d g r) := by
  obtain ⟨t,ht,_,ho⟩ := recorded_value d g r
  rw [readPort, ht, Option.bind_some, ho]

open Lean.Grind

variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K]
  [OrderedRing K] {d : Nat} {R : K}

def planeValue (d n : Nat) (R : K) := exactValue d (Matrix.ops n R) (Matrix.seed R (Matrix.eye n 1))

theorem scalar_failure (hd : 2 ≤ d) (h : 1 < R) (cap : R ≤ 2^(d-1)) :
    0 < exactValue d (scalar R) R ∧ exactValue d (scalar R) R < 1 := by
  have tr := scalar_transport h
  have hf := program_failure tr (show 0 < d by omega) h cap (scalar_small tr h)
  rw [exactValue_eq]
  exact ⟨hf.1.1,hf.2⟩

theorem corrected_failure (hd : 2 ≤ d) (h : 1 < R) (cap : R ≤ 2^(d-1)) :
    0 < exactValue d (corrected R) R ∧ exactValue d (corrected R) R < 1 := by
  have tr := corrected_transport h
  have hf := program_failure tr (show 0 < d by omega) h cap (corrected_small tr h)
  rw [exactValue_eq]
  exact ⟨hf.1.1,hf.2⟩

/-- The corrected gates here are the original inverse expressions, including
the local normalizers at identity inputs, not just their simplified fractions. -/
theorem exact_failure (hd : 2 ≤ d) (h : 1 < R) (cap : R ≤ 2^(d-1)) :
    (0 < exactValue d (scalar R) R ∧ exactValue d (scalar R) R < 1) ∧
    Matrix.BooleanFailure (exactValue d (Matrix.boolean R) R) ∧
    ∀ n, Matrix.PlaneFailure (planeValue d n R) :=
  ⟨scalar_failure hd h cap, Matrix.failure h _ _ (corrected_failure hd h cap).2⟩

theorem compiled_failure (hd : 2 ≤ d) (h : 1 < R) (cap : R ≤ 2^(d-1)) :
    (∃ x, readPort d (scalar R) R = some x ∧ 0 < x ∧ x < 1) ∧
    (∃ y, readPort d (Matrix.boolean R) R = some y ∧ Matrix.BooleanFailure y) ∧
    ∀ n, ∃ A, readPort d (Matrix.ops n R) (Matrix.seed R (Matrix.eye n 1)) = some A ∧
      Matrix.PlaneFailure A := by
  obtain ⟨hx,hy,hm⟩ := exact_failure hd h cap
  exact ⟨⟨_,readPort_eq ..,hx⟩,⟨_,readPort_eq ..,hy⟩,fun n => ⟨_,readPort_eq ..,hm n⟩⟩

/-- A single family of schedules and a single terminal port work for every
scale in the interval, over any linearly ordered field. -/
theorem prop_pressure (d : Nat) (hd : 2 ≤ d) :
    width d = 2*d + 17 ∧ (network d).length = 16 + ((List.range d).map (fun i => (i+1)^2)).sum ∧
    (∀ p ∈ network d, p.1 ≠ p.2) ∧ (gates d).countP BGate.isCmp = size d ∧
    port d + 2 = 2 * (gates d).length ∧
    (∃ s, bRun (fun _ => true) (gates d) = some s ∧ s.time = width d + size d ∧
      s.used.Nodup ∧ port d ∉ s.used ∧ s.out (port d) = some true) ∧
    (∀ N, (planeGates N d).countP isMeetJoin = size d ∧
      ∃ t, Model.run (fun _ => true) (planeGates N d) = some t ∧ t.time = width d + size d ∧
        t.used.Nodup ∧ t.out (port d) = some (.plane .top)) ∧
    ∀ R : K, 1 < R → R ≤ 2^(d-1) →
      (0 < exactValue d (scalar R) R ∧ exactValue d (scalar R) R < 1) ∧
      Matrix.BooleanFailure (exactValue d (Matrix.boolean R) R) ∧
      ∀ n, Matrix.PlaneFailure (planeValue d n R) :=
  ⟨rfl,network_length d,distinct d,gates_count d,target_is_last_meet d,boolean_execution d,
    fun N => ⟨plane_count N d,plane_execution N d⟩,fun _ => exact_failure hd⟩

#print axioms plane_execution
#print axioms compiled_failure
#print axioms prop_pressure

end CCV.Pressure
