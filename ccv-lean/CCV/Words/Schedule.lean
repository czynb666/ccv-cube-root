import CCV.Words.Wiring

namespace CCV.Words.Schedule

open Wire

/-- A reverse topological list of internal nodes. Literals and input pins are sources. -/
abbrev Bank := List Expr

def Has (e : Expr) (r : Bank) : Prop :=
  match e with
  | .lit _ | .var _ => True
  | _ => e ∈ r

def Can (r : Bank) : Expr → Prop
  | .and a b | .or a b | .xor a b => Has a r ∧ Has b r
  | .not a => Has a r
  | _ => False

inductive Ext (r : Bank) : Bank → Prop
  | refl : Ext r r
  | step {s e} : Ext r s → Can s e → Ext r (e :: s)

def Ready (w : Nat) (x : Word) (r : Bank) := ∀ i, i < w → Has (x i) r

/-- The bound is on the length of a witnessed schedule extension. -/
def Build (r : Bank) (n : Nat) (P : Bank → Prop) : Prop :=
  ∃ s, Ext r s ∧ s.length ≤ r.length + n ∧ P s

variable {r s u : Bank} {a b c e : Expr} {w n m k : Nat} {x y : Word} {P Q : Bank → Prop}

theorem Ext.trans (h : Ext r s) (g : Ext s u) : Ext r u := by
  induction g with
  | refl => exact h
  | step _ he ih => exact .step ih he

theorem Ext.mem (h : Ext r s) (he : e ∈ r) : e ∈ s := by
  induction h with
  | refl => exact he
  | step _ _ ih => exact List.mem_cons_of_mem _ ih

theorem Has.keep (ha : Has a r) (h : Ext r s) : Has a s := by
  cases a <;> first | exact True.intro | exact h.mem ha

theorem Ready.keep (hx : Ready w x r) (h : Ext r s) : Ready w x s :=
  fun i hi => (hx i hi).keep h

theorem Ready.take (hx : Ready w x r) (hk : k ≤ w) : Ready k x r :=
  fun i hi => hx i (Nat.lt_of_lt_of_le hi hk)

theorem Ready.low (hx : Ready w x r) (k : Nat) : Ready k (Wire.low w x) r := by
  intro i _
  unfold Wire.low
  split
  · exact hx _ ‹_›
  · exact True.intro

theorem Ready.drop (hx : Ready w x r) (k : Nat) : Ready w (Wire.drop w k x) r :=
  fun i _ => hx.low (k+i+1) (k+i) (Nat.lt_succ_self _)

theorem unit_ready (j : Nat) : Ready w (unitAt j) r := fun _ _ => True.intro

theorem Build.done (hp : P r) : Build r n P := ⟨r, .refl, Nat.le_add_right _ _, hp⟩

theorem Build.mono (h : Build r n P) (le : n ≤ m) : Build r m P := by
  obtain ⟨s, hs, hn, hp⟩ := h
  exact ⟨s, hs, by omega, hp⟩

theorem Build.map (h : Build r n P) (f : ∀ s, Ext r s → P s → Q s) : Build r n Q := by
  obtain ⟨s, hs, hn, hp⟩ := h
  exact ⟨s, hs, hn, f s hs hp⟩

theorem Build.bind (h : Build r n P) (f : ∀ s, Ext r s → P s → Build s m Q) :
    Build r (n+m) Q := by
  obtain ⟨s, hs, hn, hp⟩ := h
  obtain ⟨u, hu, hm, hq⟩ := f s hs hp
  exact ⟨u, hs.trans hu, by omega, hq⟩

theorem emit (h : Can r e) : Build r 1 (Has e) := by
  refine ⟨e :: r, .step .refl h, Nat.le_refl _, ?_⟩
  cases e <;> simp [Has]

theorem band (ha : Has a r) (hb : Has b r) : Build r 1 (Has (.and a b)) := emit ⟨ha,hb⟩
theorem bor (ha : Has a r) (hb : Has b r) : Build r 1 (Has (.or a b)) := emit ⟨ha,hb⟩
theorem bxor (ha : Has a r) (hb : Has b r) : Build r 1 (Has (.xor a b)) := emit ⟨ha,hb⟩
theorem bnot (ha : Has a r) : Build r 1 (Has (.not a)) := emit ha

theorem each (h : ∀ s, Ext r s → ∀ i, i < w → Build s n (Has (x i))) :
    Build r (w*n) (Ready w x) := by
  induction w with
  | zero => exact Build.done (fun _ hi => by omega)
  | succ w ih =>
    rw [Nat.succ_mul]
    refine (ih (fun s hs i hi => h s hs i (by omega))).bind fun s hs hx => ?_
    refine (h s hs w (Nat.lt_succ_self w)).map fun u hu he i hi => ?_
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with h | h
    · subst i; exact he
    · exact (hx i h).keep hu

theorem mux (hc : Has c r) (hx : Ready w x r) (hy : Ready w y r) :
    Build r (w*4) (Ready w (choose c x y)) := by
  refine each fun s hs i hi => ?_
  have ha := (hx i hi).keep hs
  have hb := (hy i hi).keep hs
  have ht := hc.keep hs
  refine (band ht ha).bind (m := 3) fun _ h₁ hleft => ?_
  refine (bnot (ht.keep h₁)).bind (m := 2) fun _ h₂ hn => ?_
  refine (band hn (hb.keep (h₁.trans h₂))).bind (m := 1) fun _ h₃ hright => ?_
  exact bor (hleft.keep (h₂.trans h₃)) hright

/-- A complete binary tree with leaf allowance `L` and merge allowance `J`. -/
def slots (h L J : Nat) := 2^h * L + (2^h-1)*J

theorem slots_zero (L J : Nat) : slots 0 L J = L := by simp [slots]

theorem slots_succ (h L J : Nat) :
    slots (h+1) L J = slots h L J + (slots h L J + J) := by
  have := Nat.two_pow_pos h
  rw [slots, slots, Nat.pow_succ, Nat.mul_two,
    show 2^h + 2^h - 1 = (2^h-1) + (2^h-1) + 1 by omega]
  simp only [Nat.add_mul, Nat.one_mul]
  omega

end CCV.Words.Schedule
