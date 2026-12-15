import CCV.Encoding.ExtraBits
import CCV.Model.Core

namespace CCV.Encoding.Extra.Mixed

open Model

variable {m n N : Nat}

/-- Each row reserves two ports, two labels and one explicit image for each atom. -/
structure Record (N : Nat) where
  tag : Nat
  p : Nat := 0
  q : Nat := 0
  a : Nat := 0
  b : Nat := 0
  images : Fin N → Nat := fun _ => 0

theorem Record.eq_iff (r t : Record N) : r = t ↔ r.tag = t.tag ∧ r.p = t.p ∧ r.q = t.q ∧
    r.a = t.a ∧ r.b = t.b ∧ ∀ i, r.images i = t.images i := by
  cases r; cases t
  simp only [Record.mk.injEq, funext_iff]

instance : DecidableEq (Record N) := fun r t => decidable_of_iff _ (Record.eq_iff r t).symm

def code : Gate N → Record N
  | .pad => { tag := 0 }
  | .input p => { tag := 1, p }
  | .const false => { tag := 2 }
  | .const true => { tag := 3 }
  | .drop p => { tag := 4, p }
  | .copy p => { tag := 5, p }
  | .neg p => { tag := 6, p }
  | .cmp p q => { tag := 7, p, q }
  | .load .bot => { tag := 8 }
  | .load .top => { tag := 9 }
  | .load (.atom i) => { tag := 10, a := i.val }
  | .dual p => { tag := 11, p }
  | .perm f p => { tag := 12, p, images := fun i => (f i).val }
  | .meetJoin p q => { tag := 13, p, q }
  | .pack i j p q => { tag := 14, p, q, a := i.val, b := j.val }
  | .split i p => { tag := 15, p, a := i.val }

def Record.parse (r : Record N) : Option (Gate N) :=
  match r.tag with
  | 0 => some .pad
  | 1 => some (.input r.p)
  | 2 => some (.const false)
  | 3 => some (.const true)
  | 4 => some (.drop r.p)
  | 5 => some (.copy r.p)
  | 6 => some (.neg r.p)
  | 7 => some (.cmp r.p r.q)
  | 8 => some (.load .bot)
  | 9 => some (.load .top)
  | 10 => if h : r.a < N then some (.load (.atom ⟨_, h⟩)) else none
  | 11 => some (.dual r.p)
  | 12 => if h : ∀ i, r.images i < N then some (.perm (fun i => ⟨_, h i⟩) r.p) else none
  | 13 => some (.meetJoin r.p r.q)
  | 14 => if h : r.a < N ∧ r.b < N then some (.pack ⟨_, h.1⟩ ⟨_, h.2⟩ r.p r.q) else none
  | 15 => if h : r.a < N then some (.split ⟨_, h⟩ r.p) else none
  | _ => none

theorem parse_code (g : Gate N) : (code g).parse = some g := by
  cases g with
  | const b => cases b <;> rfl
  | load u => cases u <;> simp [code, Record.parse]
  | perm f p => simp [code, Record.parse]
  | pack i j p q => simp [code, Record.parse]
  | split i p => simp [code, Record.parse]
  | _ => rfl

def InputOK (m : Nat) : Gate N → Prop
  | .input i => i < m
  | _ => True

instance (g : Gate N) : Decidable (InputOK m g) := by cases g <;> simp only [InputOK] <;> infer_instance

/-- Re-encoding also checks *every* unused field, including unused images. -/
def Record.decode (m : Nat) (r : Record N) : Option (Gate N) :=
  r.parse.bind fun g => if r = code g ∧ InputOK m g then some g else none

theorem Record.decode_iff {r : Record N} {g : Gate N} :
    r.decode m = some g ↔ r = code g ∧ InputOK m g := by
  constructor
  · rw [Record.decode, Option.bind_eq_some_iff]
    rintro ⟨u, _, he⟩
    split at he
    next h => cases Option.some.inj he; exact h
    next => contradiction
  · rintro ⟨rfl, h⟩
    simp [Record.decode, parse_code, h]

theorem Record.reject_iff {r : Record N} :
    r.decode m = none ↔ ¬ ∃ g, r = code g ∧ InputOK m g := by
  simp only [← Record.decode_iff, ← Option.isSome_iff_exists]
  cases r.decode m <;> simp

def Record.entry (r : Record N) : Nat → Nat
  | 0 => r.tag
  | 1 => r.p
  | 2 => r.q
  | 3 => r.a
  | 4 => r.b
  | j+5 => if h : j < N then r.images ⟨j, h⟩ else 0

def Record.read (N : Nat) (f : Nat → Nat) : Record N :=
  ⟨f 0, f 1, f 2, f 3, f 4, fun i => f (i.val + 5)⟩

theorem Record.read_eq {f : Nat → Nat} {r : Record N}
    (hf : ∀ j, j < N + 5 → f j = r.entry j) : Record.read N f = r := by
  apply (Record.eq_iff _ _).mpr
  exact ⟨hf 0 (by omega), hf 1 (by omega), hf 2 (by omega), hf 3 (by omega), hf 4 (by omega),
    fun i => by simpa [Record.read, Record.entry] using hf (i.val+5) (by omega)⟩

def Bounded (m n : Nat) (g : Gate N) := InputOK m g ∧ ∀ p ∈ g.refs, p < 2*n

def size (m n N : Nat) := width (15 + m + 2*n + N)

private theorem fields_fit {g : Gate N} (h : Bounded m n g) :
    let r := code g
    r.tag ≤ 15 ∧ r.p ≤ m + 2*n ∧ r.q ≤ 2*n ∧ r.a ≤ N ∧ r.b ≤ N ∧ ∀ i, r.images i ≤ N := by
  cases g with
  | load u => cases u <;> simp [code] <;> omega
  | const b => cases b <;> simp [code]
  | _ => simp [Bounded, Gate.refs, InputOK, code] at * <;> omega

theorem entry_fits {g : Gate N} (h : Bounded m n g) (j : Nat) :
    (code g).entry j < 2 ^ size m n N := by
  obtain ⟨ht, hp, hq, ha, hb, hf⟩ := fields_fit h
  apply fits
  rw [Record.entry.eq_def]
  split <;> try omega
  split
  next hj => exact Nat.le_trans (hf ⟨_, hj⟩) (by omega)
  next => omega

#print axioms Record.decode_iff
#print axioms Record.reject_iff
#print axioms entry_fits

end CCV.Encoding.Extra.Mixed
