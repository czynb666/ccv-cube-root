import CCV.MixedBridge.Width
import CCV.MixedBridge.Transition
import CCV.MixedDag.Main

namespace CCV.MixedBridge
open MixedSeries MixedDag Sharing Series

variable {m n b i : Nat} {F : System Rat} {R : System Fraction} {x : Seq}

def core (m n b : Nat) := layered m n (bits n b)
def input (m n b : Nat) (R : System Fraction) := tape n (bits n b) (integer m n R)
def pins (m n b : Nat) := layeredOut m n (bits n b)
def word (m n b : Nat) (R : System Fraction) (i : Nat) :=
  signedAt (core m n b) (input m n b R) (bits n b + 2) (pins m n b i)

theorem word_exact (hb : SmallInput n b R) (hp : Presents n R F) (ho : Ordered m n F)
    (hi : i < n) : word m n b R i = solve m n (integer m n R) i :=
  (layered_correct (fits hb hp ho) i hi).value

theorem coefficient (hb : SmallInput n b R) (hp : Presents n R F) (ho : Ordered m n F)
    (hx : Solution n F x) (hi : i < n) :
    (word m n b R i : Rat) = x i * power (common n R) (weight m i) := by
  rw [word_exact hb hp ho hi,integer_exact hp ho hx hi]

theorem core_budget : ∃ a, ∀ m n b,
    let C := core m n b
    C.inputs = inputBits n (bits n b) ∧ C.size ≤ (n + bits n b + 2)^a ∧
    (∀ i, i < C.size → C.depth i ≤ depthConst * rounds (n + bits n b + 2)^4) ∧
    (∀ i, i < n → DivBus C (bits n b + 2) (solveD n (bits n b)) (pins m n b i)) ∧
    ∀ R F x, SmallInput n b R → Presents n R F → Ordered m n F → Solution n F x →
      (input m n b R).length = C.inputs ∧
      ∀ i, i < n → (word m n b R i : Rat) = x i * power (common n R) (weight m i) := by
  obtain ⟨a,ha⟩ := layered_budget
  refine ⟨a,fun m n b => ?_⟩
  obtain ⟨hx,hs,hd⟩ := ha m n (bits n b)
  refine ⟨hx,hs,hd,fun i hi => layered_bus m _ hi,?_⟩
  intro R F x hb hp ho hs
  exact ⟨(tape_length _ _ _).trans hx.symm,fun _ hi => coefficient hb hp ho hs hi⟩

theorem build {v : Trace} {ρ : Env} {a d : Nat} {p : System Bus}
    (hb : SmallInput n b R) (hp : Presents n R F) (ho : Ordered m n F)
    (hs : ZSystem v ρ a d (bits n b+2) n p (integer m n R)) :
    Spec v a (compactB m n (bits n b) p) (solveN n (bits n b)) (fun z =>
      ZVec v ρ (a + solveN n (bits n b)) (d + solveD n (bits n b)) (bits n b+2) n z
        (solve m n (integer m n R))) :=
  compact_spec (fits hb hp ho) hs

open Spin.Coordinates Slots MixedTensor

variable {k L P g : Nat} {hn : 3 ≤ k+1} {r D e : Rat}
  {nodes : List (Mix.Node (k+1))} {y : Nat → Data k}

/-- The assertion compares a signed word in a shared physical circuit with
    a coefficient of the independent frozen table, not with a circuit trace. -/
theorem stage_word (H : Mix.Stage hn r nodes y L g D e) (hP : 0 < P) (hp : nodes.length ≤ P)
    (hR : Presents (L*(P*(k+1))) R (system hn r nodes y P)) (hb : SmallInput (L*(P*(k+1))) b R)
    {t c : Nat} (ht : t < L) (hi : i < nodes.length) (hc : c < k+1) :
    let m := P*(k+1)
    let j := start P k t i + c
    (word m (L*m) b R j : Rat) = coord ((Mix.tables hn r nodes y L i).coeff (t+1)) c *
      power (common (L*m) R) (weight m j) := by
  obtain ⟨ho,hx⟩ := stage H hP hp
  have he := coefficient hb hR ho hx (address_lt (Nat.lt_of_lt_of_le hi hp) ht hc)
  rw [flat_at _ hi hp hc] at he
  exact he

#print axioms core_budget
#print axioms build
#print axioms stage_word

end CCV.MixedBridge
