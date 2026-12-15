import CCV.HistoryVerifier.ClockTapes
import CCV.Generator.Boot

namespace CCV.HistoryVerifier
open Replay Generator

/-- Physical projection of a state. The register file is reused from its
    low end. The other components are the two scan stacks, five Boot
    stacks and five generator stacks. -/
structure Usage (bits : Nat) where
  reg : Nat
  addr : Nat
  back : Nat
  boot : Tape → Nat
  gen : Clock.Stack → Nat
  account : reg + addr + back +
    (boot .root + boot .main + boot .aux + 4 * (boot .past + boot .todo)) +
    (gen .main + gen .aux + gen .room + gen .timer + gen .low) = bits

namespace Usage

def fixed (b : Nat) : Usage b := ⟨b, 0, 0, fun _ => 0, fun _ => 0, rfl⟩

def merge {a b : Nat} (x : Usage a) (y : Usage b) : Usage (a+b) :=
  ⟨x.reg + y.reg, x.addr + y.addr, x.back + y.back, fun z => x.boot z + y.boot z,
    fun z => x.gen z + y.gen z, by have := x.account; have := y.account; omega⟩

def scan : (s : Scan.Cfg) → Usage (Scan.cost s)
  | .borrow _ a r | .restore _ a r => ⟨0, a.length, r.length, fun _ => 0, fun _ => 0,
      by simp [Scan.cost]⟩
  | .clear _ r => ⟨0, 0, r.length, fun _ => 0, fun _ => 0, by simp [Scan.cost]⟩
  | .done _ => fixed 0

def evaluator {f g : Gen} (s : Boot.Cfg f g) : Usage (Boot.live s) :=
  ⟨0, 0, 0, fun z => Boot.height z s, fun _ => 0, by
    simp [Boot.height, Boot.live, Replay.cost, Tape.height]⟩

def generator {g : Gen} (s : Clock.State g) : Usage (Clock.cost g s) :=
  ⟨0, 0, 0, fun _ => 0, fun z => z.height s, by simp [Clock.cost_eq]⟩

inductive Track where
  | reg | addr | back
  | boot (t : Tape)
  | gen (t : Clock.Stack)

def Track.width : Track → Nat
  | .boot t => t.payload + 1
  | _ => 2

def height {b : Nat} (u : Usage b) : Track → Nat
  | .reg => u.reg
  | .addr => u.addr
  | .back => u.back
  | .boot t => u.boot t
  | .gen t => u.gen t

theorem le {b : Nat} (u : Usage b) (t : Track) : u.height t ≤ b := by
  have := u.account
  cases t with
  | boot z => cases z <;> simp only [height] <;> omega
  | gen z => cases z <;> simp only [height] <;> omega
  | _ => simp only [height]; omega

def sum (f : Track → Nat) : Nat :=
  f .reg + f .addr + f .back +
  f (.boot .root) + f (.boot .main) + f (.boot .aux) + f (.boot .past) + f (.boot .todo) +
  f (.gen .main) + f (.gen .aux) + f (.gen .room) + f (.gen .timer) + f (.gen .low)

theorem sum_le {f : Track → Nat} {b : Nat} (h : ∀ t, f t ≤ t.width*b) : sum f ≤ 32*b := by
  have h₀ := h .reg
  have h₁ := h .addr
  have h₂ := h .back
  have h₃ := h (.boot .root)
  have h₄ := h (.boot .main)
  have h₅ := h (.boot .aux)
  have h₆ := h (.boot .past)
  have h₇ := h (.boot .todo)
  have h₈ := h (.gen .main)
  have h₉ := h (.gen .aux)
  have h₁₀ := h (.gen .room)
  have h₁₁ := h (.gen .timer)
  have h₁₂ := h (.gen .low)
  simp only [sum, Track.width, Tape.payload] at *; omega

#print axioms merge
#print axioms sum_le

end Usage
end CCV.HistoryVerifier
