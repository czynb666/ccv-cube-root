import CCV.IndexExpr.Generator
import CCV.IndexExpr.Subst
import CCV.Sharing.Address

namespace CCV.MixedDigits.Control
open Registers IndexExpr Replay

variable {v L r : Nat} {s : Bank v}

/-- Little-endian tuple of short indices, with no field for a computed answer. -/
def pack (b : Nat) : {v : Nat} → Bank v → Nat
  | 0, _ => 0
  | v+1, s => pack b (fun i : Fin v => s i.succ) * b + s 0

def Short (r L : Nat) (s : Bank v) := ∀ i, s i < (L+2)^r

theorem Short.push {a : Nat} (h : Short r L s) (ha : a < (L+2)^r) :
    Short r L (IndexExpr.push a s) := by
  intro i
  cases i using Fin.cases with
  | zero => exact ha
  | succ j => exact h j

theorem Short.tail {s : Bank (v+1)} (h : Short r L s) :
    Short r L (fun i : Fin v => s i.succ) := fun i => h i.succ

theorem pack_lt (h : Short r L s) : pack ((L+2)^r) s < (L+2)^(r*v) := by
  induction v with
  | zero => simp [pack]
  | succ v ih =>
    rw [pack, Nat.mul_succ, Nat.pow_add]
    exact Sharing.lane_bound (ih h.tail) (h 0)

def field (b u : Expr 1) : Nat → Expr 1
  | 0 => u % b
  | i+1 => field b (u / b) i

theorem field_eval (b u : Expr 1) (x : Bank 1) (h : Short r L s)
    (hb : b.eval L x = (L+2)^r) (hu : u.eval L x = pack ((L+2)^r) s) (i : Fin v) :
    (field b u i.val).eval L x = s i := by
  induction v generalizing u with
  | zero => exact Fin.elim0 i
  | succ v ih =>
    rw [pack] at hu
    have lanes := Sharing.lane_unpack (pack ((L+2)^r) (fun j : Fin v => s j.succ)) (h 0)
    cases i using Fin.cases with
    | zero =>
      change u.eval L x % b.eval L x = s 0
      rw [hb, hu, lanes.2]
    | succ i =>
      apply ih (u / b) h.tail _ i
      change u.eval L x / b.eval L x = _
      rw [hb, hu, lanes.1]

def closed (r : Nat) (e : Expr v) : Expr 1 :=
  e.subst fun i => field ((Expr.param + 2).powC r) Expr.idNo i.val

theorem eval_closed (e : Expr v) (h : Short r L s) :
    (closed r e).eval L (arg (pack ((L+2)^r) s)) = e.eval L s := by
  rw [closed, Expr.eval_subst]
  apply congrArg (fun x => e.eval L x)
  funext i
  exact field_eval _ _ _ h (by rw [Expr.eval_powC]; rfl) rfl i

/-- All three statements concern the very same program and encoded request.
    `budget d L = (regs * exponent d + 1) * sizeBits L`. -/
structure Executes (g : GateExpr 1) (d L i : Nat) (a : Gate) : Prop where
  fit : i < 2 ^ g.width d L
  regs : Yields L (g.width d L) g.query (start g.src i) a
  run : ∀ q, Run g.gen.step g.gen.cost (g.budget d L)
    (g.gen.start (parameter L) q (word (g.width d L) i))
    (g.gen.stop a.tag (a.out (g.width d L) q))
  peak : ∀ q, let init := g.gen.start (parameter L) q (word (g.width d L) i)
    ∃ t, Run.iter g.gen.step init t = some (g.gen.stop a.tag (a.out (g.width d L) q)) ∧
      Run.peak g.gen.step g.gen.cost init t = g.regs * g.width d L + 1

theorem execute {d i : Nat} (g : GateExpr 1) (hi : i < (L+2)^d) :
    Executes g d L i (g.eval L (arg i)) := by
  exact ⟨Nat.lt_of_lt_of_le hi (Expr.fit_degree L (by unfold GateExpr.exponent; omega)),
    g.at_id d (Nat.le_refl _) hi, g.run d hi, g.exact_peak d hi⟩

def Computes (r : Nat) (e : Expr v) (L : Nat) (s : Bank v) (a : Nat) : Prop :=
  Executes (closed r e).pin (r*v) L (pack ((L+2)^r) s) (.inp a)

theorem computes (e : Expr v) (h : Short r L s) : Computes r e L s (e.eval L s) := by
  rw [Computes, ← eval_closed e h]
  exact execute _ (pack_lt h)

theorem Computes.fit {e : Expr v} {a : Nat} (h : Computes r e L s a) :
    a < 2 ^ (closed r e).pin.width (r*v) L := by
  have y := h.regs
  cases y with
  | pre run out =>
    cases out with
    | inp => exact run.fits (param_fits L (show 0 < (closed r e).pin.exponent (r*v) from
        Nat.le_max_left ..)) (Fits.start _ (Executes.fit h)) _

def asLit (e : Expr 1) : GateExpr 1 := .branch e 1 (.lit false) (.lit true)

def Emits (r : Nat) (e : Expr v) (L : Nat) (s : Bank v) (a : Bool) : Prop :=
  Executes (asLit (closed r e)) (r*v) L (pack ((L+2)^r) s) (.lit a)

theorem emits (e : Expr v) (h : Short r L s) {a : Bool} (he : e.eval L s = a.toNat) :
    Emits r e L s a := by
  have g := execute (asLit (closed r e)) (pack_lt h)
  rw [asLit, GateExpr.eval, eval_closed e h, he] at g
  cases a <;> exact g

#print axioms eval_closed
#print axioms execute
#print axioms computes
#print axioms Computes.fit
#print axioms emits

end CCV.MixedDigits.Control
