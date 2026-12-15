import CCV.MixedCursor.Jobs
import CCV.MixedRoots.Coeff

namespace CCV.MixedCursor
open BuildCursor IndexExpr
open MixedStatic (column)
open MixedDigits (probesB fieldB)

variable {z i : Nat}

def row (P k p : E) := p % ((MixedRoots.Shape.pad (.ofExpr P)).term * (k+1)) / (k+1)
def probe (k r : E) : E := .iteLt r 1 k ((r-1) % (k+1) - 1)
def absent (den : Bool) (l : E) : E := if den then TreeCursor.Twig.digit 1 l else 0

private theorem row_eq (P k p : E) : val z i (row P k p) =
    MixedStatic.rowIndex (val z i P) (val z i k) (val z i p) :=
  congrArg (fun w => val z i p % (w*(val z i k+1)) / (val z i k+1))
    ((MixedRoots.Shape.pad (.ofExpr P)).spec z (arg i))

private theorem probe_eq (k r : E) :
    val z i (probe k r) = ((column (val z i r)).probe (val z i k)).val := by
  change (if val z i r < 1 then val z i k else (val z i r-1)%(val z i k+1)-1) = _
  cases val z i r <;> rfl

private theorem absent_eq (den : Bool) (l : E) :
    val z i (absent den l) = (MixedDigits.empty den (val z i l)).toNat := by
  cases den with
  | false => rfl
  | true => exact MixedDigits.Control.eval_bit 1 l z (arg i)

def taps (a : E → Fraction) (den : Bool) (l u : E) :=
  read (if den then (a u).den else (a u).num) l

theorem taps_ok {a A} (ha : Table z i (FractionOK z i) a A) (den : Bool) (l : E) :
    Table z i (PinOK z i) (taps a den l) (fun u => MixedStatic.wire (A u) den (val z i l)) := by
  intro u
  cases den with
  | true => exact (ha u).den.read l
  | false => exact (ha u).num.read l

def bit (L : Lookup) (m P k p r : E) (panel : Panel) (a : E → Fraction) (den : Bool) (l : E) :=
  L.read m P k (row P k p) (probe k r) k (absent den l) panel (taps a den l)

def bitB (m P k p r : Nat) (panel : RowLayout.Grid) (a : Nat → MixedClear.Port) (den : Bool) (l : Nat) :=
  MixedDigits.Dictionary.readB m P (MixedStatic.rowIndex P k p) ((column r).probe k) (Fin.last k)
    (MixedDigits.empty den l) id panel (fun u => MixedStatic.wire (a u) den l)

variable (L : Lookup) {panel : Panel} {Q : RowLayout.Grid} {a : E → Fraction} {A : Nat → MixedClear.Port}

theorem bit_models (m P k p r : E) (hn : 3 ≤ val z i k+1) (hq : PanelOK z i panel Q)
    (ha : Table z i (FractionOK z i) a A) (den : Bool) (l : E) :
    Models z i (PinOK z i) (bit L m P k p r panel a den l)
      (bitB (val z i m) (val z i P) (val z i k) (val z i p) (val z i r) Q A den (val z i l)) := by
  have h := L.read_models m P k (row P k p) (probe k r) k (absent den l)
    (v := Fin.last (val z i k)) hn (probe_eq k r) rfl (absent_eq den l) hq (taps_ok ha den l)
  rw [row_eq] at h
  exact h

def rowBits (w n : E) (f : E → Plan E) : Plan Wire := fun b =>
  let d := tabulate w n f b
  ⟨d.size,b.wk + .var 0 * n.wk + (n.wk - 1),d.emit⟩

private theorem rowBits_models {w n : E} {f : E → Plan E} {F : Nat → Sharing.Build Nat} {N : Nat}
    (hf : ∀ l, Models z i (PinOK z i) (f l) (F (val z i l))) (he : val z i n = N)
    (hs : ∀ j b, (F j b).size = N) (ho : ∀ j b, (F j b).out = b+(N-1)) :
    Models z i (BusOK z i) (rowBits w n f) (Sharing.parB (val z i w) N F) := by
  intro b
  have h := tabulate_models (n := n) (k := w) (p := F) hf
    (fun j _ s => (hs j s).trans he.symm) b
  rw [he] at h
  refine ⟨h.size,?_,h.gate⟩
  intro t
  change wireVal z i b.wk t + t * wireVal z i n.wk t + (wireVal z i n.wk t - 1) =
    (F t (val z i b+t*N)).out
  rw [wk,wk,he,ho]

def digits (m P k p r : E) (y : Panel) (x : E → Fraction) (den : Bool) : Plan Wire :=
  let B := (MixedRoots.Shape.precision (.ofExpr P) (.ofExpr k)).term
  let N := (MixedRoots.Coeff.probe (.ofExpr m) (.ofExpr P) (.ofExpr (k+1))).term
  rowBits (B+2) N (bit L m P k p r y x den)

private theorem digits_models (m P k p r : E) (hn : 3 ≤ val z i k+1) (hq : PanelOK z i panel Q)
    (ha : Table z i (FractionOK z i) a A) (den : Bool) :
    Models z i (BusOK z i) (digits L m P k p r panel a den)
      (Sharing.parB (MixedBridge.precision (val z i P) (val z i k)+2)
        (MixedProbe.cost (val z i m) (val z i P) (val z i k+1))
        (bitB (val z i m) (val z i P) (val z i k) (val z i p) (val z i r) Q A den)) := by
  let w := (MixedRoots.Shape.precision (.ofExpr P) (.ofExpr k)).term
  have he : val z i (w+2) = MixedBridge.precision (val z i P) (val z i k)+2 :=
    congrArg (· + 2) (MixedRoots.Shape.eval_precision (.ofExpr P) (.ofExpr k) z (arg i))
  rw [← he]
  exact rowBits_models (w := w+2) (bit_models L m P k p r hn hq ha den)
    (MixedRoots.Coeff.eval_probe (.ofExpr m) (.ofExpr P) (.ofExpr (k+1)) z (arg i))
    (fun _ _ => rfl) (fun _ _ => rfl)

def probes (m P k p r : E) (y : Panel) (x : E → Fraction) : Plan Fraction :=
  chain (digits L m P k p r y x false) fun num =>
  chain (digits L m P k p r y x true) fun den => skip ⟨num,den⟩

theorem probes_models (m P k p r : E) (hn : 3 ≤ val z i k+1) (hq : PanelOK z i panel Q)
    (ha : Table z i (FractionOK z i) a A) :
    Models z i (FractionOK z i) (probes L m P k p r panel a)
      (probesB (val z i m) (val z i P) (val z i k) id Q (val z i p) (column (val z i r)) A) := by
  unfold probes probesB MixedStatic.pairBitsB MixedCoefficients.Ports.pairB
  refine (digits_models L m P k p r hn hq ha false).chain fun _ _ hx => ?_
  exact (digits_models L m P k p r hn hq ha true).chain fun _ _ hy => skip_models ⟨hx,hy⟩

def field (D : Emitter) (m P k W : E) (y : Panel) (bank : MixedDigits.Scale.Wires) (p r : E) :=
  chain (jobs D m P k W bank p r) (probes L m P k p r y)

theorem field_models (D : Emitter) (m P k W p r : E) {b B}
    (hn : 3 ≤ val z i k+1) (hq : PanelOK z i panel Q) (hb : MixedDigits.Scale.BankOK z i b B) :
    Models z i (FractionOK z i) (field L D m P k W panel b p r)
      (fieldB (val z i m) (val z i P) (val z i k) (val z i W) id Q B (val z i p) (column (val z i r))) := by
  unfold field fieldB
  exact (jobs_models D m P k W p r hn hb).chain fun _ _ ha => probes_models L m P k p r hn hq ha

#print axioms bit_models
#print axioms probes_models
#print axioms field_models

end CCV.MixedCursor
