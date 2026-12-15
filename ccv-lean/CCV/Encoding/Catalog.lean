import CCV.Encoding.Format
import CCV.Encoding.TreeFold
import CCV.Encoding.Counter

namespace CCV.Encoding

open Model Words

def Inputs (m : Nat) (gs : List BGate) : Prop :=
  ∀ (i a : Nat), gs[i]? = some (BGate.input a) → a < m

def Candidate (n m : Nat) (g : BGate) : Prop :=
  (∀ a, g = .input a → a < m) ∧ ∀ p ∈ g.refs, p < 2*n

structure Parsed (w n m : Nat) (ρ : Nat → Bool) (gs : List BGate) : Prop where
  decoded : decodeNet w n ρ = some gs
  bounded : ∀ (i : Nat) g, gs[i]? = some g → Candidate n m g

variable {w n m h d i : Nat} {ρ : Nat → Bool} {gs : List BGate} {g : BGate}

theorem Parsed.length (a : Parsed w n m ρ gs) : gs.length = n :=
  (decodeNet_iff.mp a.decoded).1

theorem Parsed.inputs (a : Parsed w n m ρ gs) : Inputs m gs :=
  fun i k e => (a.bounded i _ e).1 k rfl

theorem row_lt (hd : decodeNet w n ρ = some gs) (e : gs[i]? = some g) : i < n := by
  rw [← (decodeNet_iff.mp hd).1]
  exact List.getElem?_eq_some_iff.mp e |>.choose

/-- Candidate addresses depend on the declared port and input counts, not on `2^w`. -/
def anyGate (n m : Nat) (f : BGate → Expr) : Expr :=
  .or (.or (.or (f .pad) (anyTree m fun a => f (.input a)))
           (.or (f (.const false)) (f (.const true))))
      (.or (.or (anyTree (2*n) fun p => f (.drop p)) (anyTree (2*n) fun p => f (.copy p)))
           (.or (anyTree (2*n) fun p => f (.neg p))
             (anyTree (2*n) fun p => anyTree (2*n) fun q => f (.cmp p q))))

theorem eval_anyGate (ρ : Nat → Bool) (n m : Nat) (f : BGate → Expr) :
    (anyGate n m f).eval ρ = true ↔ ∃ g, Candidate n m g ∧ (f g).eval ρ = true := by
  simp only [anyGate, Expr.eval, Bool.or_eq_true, eval_anyTree]
  constructor
  · rintro (((hp | ⟨a, ha, hi⟩) | (hf | ht)) |
      ((⟨p, hp, hd⟩ | ⟨p, hp, hc⟩) | (⟨p, hp, hn⟩ | ⟨p, hp, q, hq, he⟩)))
    · exact ⟨.pad, by simp [Candidate, BGate.refs], hp⟩
    · exact ⟨.input a, by simp [Candidate, BGate.refs, ha], hi⟩
    · exact ⟨.const false, by simp [Candidate, BGate.refs], hf⟩
    · exact ⟨.const true, by simp [Candidate, BGate.refs], ht⟩
    · exact ⟨.drop p, by simp [Candidate, BGate.refs, hp], hd⟩
    · exact ⟨.copy p, by simp [Candidate, BGate.refs, hp], hc⟩
    · exact ⟨.neg p, by simp [Candidate, BGate.refs, hp], hn⟩
    · exact ⟨.cmp p q, by simp [Candidate, BGate.refs, hp, hq], he⟩
  · rintro ⟨g, ⟨hi, hb⟩, he⟩
    cases g with
    | pad => exact .inl (.inl (.inl he))
    | input a => exact .inl (.inl (.inr ⟨a, hi a rfl, he⟩))
    | const b => cases b <;> simp [he]
    | drop p => exact .inr (.inl (.inl ⟨p, hb p (by simp [BGate.refs]), he⟩))
    | copy p => exact .inr (.inl (.inr ⟨p, hb p (by simp [BGate.refs]), he⟩))
    | neg p => exact .inr (.inr (.inl ⟨p, hb p (by simp [BGate.refs]), he⟩))
    | cmp p q => exact .inr (.inr (.inr ⟨p, hb p (by simp [BGate.refs]), q,
        hb q (by simp [BGate.refs]), he⟩))

theorem depth_anyGate {f : BGate → Expr} (hn : 2*n ≤ 2 ^ h) (hm : m ≤ 2 ^ h)
    (hf : ∀ g, (f g).depth ≤ d) : (anyGate n m f).depth ≤ d + 2*h + 3 := by
  have a := hf .pad
  have b := depth_anyTree_of_le hm (fun i _ => hf (.input i))
  have c := hf (.const false)
  have e := hf (.const true)
  have r := depth_anyTree_of_le hn (fun p _ => hf (.drop p))
  have s := depth_anyTree_of_le hn (fun p _ => hf (.copy p))
  have t := depth_anyTree_of_le hn (fun p _ => hf (.neg p))
  have u := depth_anyTree_of_le hn (fun p _ => depth_anyTree_of_le hn (fun q _ => hf (.cmp p q)))
  simp only [anyGate, Expr.depth]
  omega

theorem Counter.ones_countP {f : Nat → Expr}
    (hf : ∀ i g, gs[i]? = some g → (f i).eval ρ = g.isCmp) :
    Counter.ones ρ gs.length f = gs.countP BGate.isCmp := by
  induction gs generalizing f with
  | nil => simp [Counter.ones]
  | cons g ys ih =>
    have he := hf 0 g (by simp)
    have hp : ∀ i a, ys[i]? = some a → (f (1+i)).eval ρ = a.isCmp := by
      intro i a ha
      exact hf _ _ (by simpa [Nat.add_comm] using ha)
    rw [List.length_cons, Nat.add_comm ys.length, ones_add, ih (f := fun i => f (1+i)) hp]
    simp [ones, he, List.countP_cons, Nat.add_comm]
    cases g.isCmp <;> simp

#print axioms eval_anyGate
#print axioms Counter.ones_countP

end CCV.Encoding
