import CCV.HistoryVerifier.Cursor

namespace CCV.HistoryVerifier.Virtual
open Replay Generator

variable {f g : Gen} {L : Nat}

def overhead (P L : Nat) := P + sizeBits (P+1) + sizeBits (L+1) + 2

def client (f g : Gen) (p : List Bool) (get : Fin L → Prog Bool) :
    Prog.Client (Susp f g p.length L) (Option Bool) Bool where
  load v := fetch p get (cursor v)
  charge v := Boot.live (inflate [] [] v) + overhead p.length L
  resume := resume
  usage v := (Usage.evaluator (inflate [] [] v)).merge (.fixed (overhead p.length L))

def program (f g : Gen) (p addr : List Bool) (get : Fin L → Prog Bool) : Prog Bool :=
  (client f g p get).server (.addr (f.start p none addr))

def cost (P L B w : Nat) := w + overhead P L + (B+3) + 1

/-- The `xs` in the conclusion's proof may be arbitrarily long. It is
    not a component of `program`; `get` is its only data source. -/
theorem run {p xs addr root : List Bool} {a : Bool} {B w : Nat} {get : Fin L → Prog Bool}
    (hx : xs.length = L) (hg : ∀ i : Fin L, (get i).Runs B (xs[i.val]?.getD false))
    (r : Run (Boot.next p xs) Boot.live w (Boot.start f g p addr) (.eval (final g root a))) :
    (program f g p addr get).Runs (cost p.length L B w) a := by
  apply Prog.Client.simulate (client f g p get) (inflate p xs) (c := overhead p.length L)
    (b := B+3) r rfl _ _ (s := .addr (f.start p none addr)) rfl
  · intro v; cases v <;> exact Nat.le_refl _
  · intro v
    exact ⟨_, fetch_run (p := p) hx hg (cursor v), fun _ e => forward hx v e, fun e => finished e⟩

#print axioms run

end CCV.HistoryVerifier.Virtual
