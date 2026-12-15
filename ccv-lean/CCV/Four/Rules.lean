import CCV.Four.Transfer

namespace CCV.Four

open CCV.Model CCV.Lift

/-- Analysis data only: input labels and weights never occur in an arithmetic row. -/
inductive Cert (n : Nat) where
  | bit (p : Bool) (x : Rat)
  | plane (u : Wire n)

namespace Cert

variable {n : Nat} {c : Cert n} {cs : List (Cert n)}

def tag : Cert n → Val n
  | .bit p _ => .bit p
  | .plane u => .plane u.tag

def Valid : Cert n → Prop
  | .bit _ x => 0 < x
  | .plane u => u.Valid

def losses : Cert n → List Rat
  | .bit _ x => [x]
  | .plane u => u.losses

def initial : Val n → Cert n
  | .bit p => .bit p 1
  | .plane u => .plane (Wire.initial u)

def correct : Cert n → Cert n
  | .bit p x => .bit p (x+1)
  | .plane u => .plane u.correct

theorem positive (h : c.Valid) : ∀ x ∈ c.losses, 0 < x := by
  cases c with
  | bit => exact List.forall_mem_singleton.mpr h
  | plane => exact Wire.positive h

theorem initial_spec (hn : 2 ≤ n) (t : Val n) :
    (initial t).Valid ∧ (initial t).tag = t ∧ Capacity.Small (initial t).losses := by
  cases t with
  | bit => exact ⟨show (0 : Rat) < 1 by decide, rfl, List.forall_mem_singleton.mpr (by decide)⟩
  | plane u =>
    obtain ⟨hv, ht, hs⟩ := Wire.initial_spec hn u
    exact ⟨hv, congrArg Val.plane ht, hs⟩

theorem correct_spec (hn : 2 ≤ n) (h : c.Valid) :
    c.correct.Valid ∧ Growth c.losses c.correct.losses := by
  cases c with
  | bit p x =>
    change 0 < x at h
    exact ⟨show 0 < x+1 by grind, .scalar h (by decide) (by decide)⟩
  | plane => exact Wire.correct_spec hn h

theorem correct_tag (c : Cert n) : c.correct.tag = c.tag := by
  cases c with
  | bit => rfl
  | plane u => exact congrArg Val.plane (Wire.correct_tag u)

theorem collect_growth (hn : 2 ≤ n) (h : ∀ c ∈ cs, c.Valid) :
    Growth (cs.flatMap losses) ((cs.map correct).flatMap losses) := by
  induction cs with
  | nil => exact .nil
  | cons c cs ih =>
    obtain ⟨hc, ht⟩ := List.forall_mem_cons.mp h
    exact (correct_spec hn hc).2.append (ih ht)

end Cert

/-- The six paid rules, in gate output order and *before* correction. -/
inductive Raw {n : Nat} : Gate n → List (Cert n) → List (Cert n) → Prop where
  | neg (p : Nat) (b : Bool) {x : Rat} (hx : 0 < x) :
      Raw (.neg p) [.bit b x] [.bit (!b) x]
  | dual (p : Nat) {u : Wire n} (hu : u.Valid) : Raw (.dual p) [.plane u] [.plane u.dual]
  | cmp (p q : Nat) (b d : Bool) {x y : Rat} (hx : 0 < x) (hy : 0 < y) :
      Raw (.cmp p q) [.bit b x, .bit d y]
        [.bit (b && d) (bitFork b d x y).1, .bit (b || d) (bitFork b d x y).2]
  | meetJoin (p q : Nat) {u v : Wire n} (hu : u.Valid) (hv : v.Valid) :
      Raw (.meetJoin p q) [.plane u, .plane v] [.plane (u.lower v), .plane (u.upper v)]
  | pack (p q : Nat) {i j : Fin n} (hij : i ≠ j) (b d : Bool) {x y : Rat}
      (hx : 0 < x) (hy : 0 < y) : Raw (.pack i j p q) [.bit b x, .bit d y]
        [.plane (Wire.pack i j b d x y)]
  | split (p : Nat) (i : Fin n) {u : Wire n} (hu : u.Valid) : Raw (.split i p) [.plane u]
      [.bit (Plane.split i u.tag).1 (u.splitLosses i).1,
       .bit (Plane.split i u.tag).2 (u.splitLosses i).2]

variable {n : Nat} {g : Gate n} {cs ds : List (Cert n)}

namespace Raw

theorem arity (h : Raw g cs ds) :
    1 ≤ (cs.flatMap Cert.losses).length ∧ (cs.flatMap Cert.losses).length ≤ 4 := by
  cases h with
  | neg | cmp | pack => simp [Cert.losses]
  | dual _ hu | split _ _ hu => simp [Cert.losses, Wire.length hu]
  | meetJoin _ _ hu hv => simp [Cert.losses, Wire.length hu, Wire.length hv]

theorem conserved (hn : 3 ≤ n) (h : Raw g cs ds) :
    Conserved (cs.flatMap Cert.losses) (ds.flatMap Cert.losses) := by
  cases h <;> simp only [List.flatMap_cons, List.flatMap_nil, Cert.losses, List.append_nil]
  · exact .refl (List.forall_mem_singleton.mpr (by assumption))
  · exact (Wire.dual_spec (by assumption)).2.2
  · exact bit_conserved _ _ (by assumption) (by assumption)
  · exact Wire.four hn (by assumption) (by assumption)
  · exact (Wire.pack_spec hn (by assumption) _ _ (by assumption) (by assumption)).2
  · exact Wire.split_spec (by assumption) _

theorem valid (hn : 3 ≤ n) (h : Raw g cs ds) : ∀ d ∈ ds, d.Valid := by
  have hp := (conserved hn h).output_pos
  cases h with
  | neg _ _ hx => exact List.forall_mem_singleton.mpr hx
  | dual _ hu => exact List.forall_mem_singleton.mpr (Wire.dual_spec hu).1
  | cmp | split =>
    simp only [List.flatMap_cons, List.flatMap_nil, Cert.losses, List.append_nil, List.cons_append,
      List.nil_append] at hp
    simp [Cert.Valid] at hp ⊢
    exact hp
  | meetJoin _ _ hu hv =>
    obtain ⟨hm, hj⟩ := Wire.fork_valid hn hu hv
    exact List.forall_mem_cons.mpr ⟨hm, List.forall_mem_singleton.mpr hj⟩
  | pack _ _ hij b d hx hy => exact List.forall_mem_singleton.mpr (Wire.pack_spec hn hij b d hx hy).1

theorem growth (hn : 3 ≤ n) (h : Raw g cs ds) :
    Growth (ds.flatMap Cert.losses) ((ds.map Cert.correct).flatMap Cert.losses) :=
  Cert.collect_growth (by omega) (valid hn h)

theorem replacement (hn : 3 ≤ n) (h : Raw g cs ds) :
    Capacity.Replacement (cs.flatMap Cert.losses) ((ds.map Cert.correct).flatMap Cert.losses) :=
  (conserved hn h).replacement (growth hn h) h.arity.1 h.arity.2

theorem mixed {V : Type} {A : Mixed.Ops n V} {e : Rat → V} (s : ScalarMap A e)
    (hn : 3 ≤ n) (h : Raw g cs ds) : Mixed.Update A ((cs.flatMap Cert.losses).map e)
      (((ds.map Cert.correct).flatMap Cert.losses).map e) :=
  s.update (conserved hn h) (growth hn h) h.arity.1 h.arity.2

end Raw

/-- Address-free scalar operations, including sources and free relabelings. -/
inductive Step {n : Nat} (x : Nat → Bool) : Gate n → List (Cert n) → List (Cert n) → Prop where
  | pad : Step x .pad [] []
  | drop (p c) : Step x (.drop p) [c] []
  | copy (p c) : Step x (.copy p) [c] [c]
  | perm (p) {f : Fin n → Fin n} (hf : ((List.finRange n).map f).Nodup)
      {u : Wire n} (hu : u.Valid) : Step x (.perm f p) [.plane u] [.plane (u.relabel f)]
  | source {g : Gate n} {u : Val n} (o : Mixed.Origin x g u) : Step x g [] [Cert.initial u]
  | paid {g : Gate n} {cs ds : List (Cert n)} (h : Raw g cs ds) : Step x g cs (ds.map Cert.correct)

variable {x : Nat → Bool}

theorem Step.move (hn : 3 ≤ n) (h : Step x g cs ds) :
    Capacity.SlotMove (Mixed.fee g) (cs.flatMap Cert.losses) (ds.flatMap Cert.losses) := by
  cases h with
  | pad | drop => exact .discard
  | copy => exact .perm (.refl _)
  | perm p hf hu =>
    apply Move.perm
    simp [Cert.losses, (Wire.relabel_spec hf hu).2.2]
  | @source g u o =>
    rw [show Mixed.fee g = false from (by cases o <;> rfl)]
    apply Move.source
    simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil] using
      (Cert.initial_spec (n := n) (by omega) u).2.2
  | paid h =>
    have hf : Mixed.fee g = true := by cases h <;> rfl
    rw [hf]
    exact .pay (Raw.replacement hn h)

theorem evolution (hn : 3 ≤ n) {gs : List (Gate n)} {now past : List (Cert n)}
    (h : Evolution (Step x) gs now past) : Evolution Capacity.SlotMove (gs.map Mixed.fee)
      (now.flatMap Cert.losses) (past.flatMap Cert.losses) := by
  have e := h.expand (U := fun g => Capacity.SlotMove (Mixed.fee g)) Cert.losses
    (fun _ _ _ t => Step.move hn t)
  exact e.project Mixed.fee (fun _ _ _ t => t)

theorem peak_bound (hn : 3 ≤ n) {gs : List (Gate n)} {now past : List (Cert n)}
    (h : Evolution (Step x) gs now past) {m : Nat} (hm : 0 < m) (hg : gs.countP Mixed.fee ≤ m^3)
    {c : Cert n} (hc : c ∈ past) {t : Rat} (ht : t ∈ c.losses) :
    (2 : Rat)^18 * t < (9/8 : Rat)^(4096*m) := by
  exact Capacity.rational_peak hm hg _ _ _ (evolution hn h) (by rw [fee_count]; exact Nat.le_refl _)
    t (List.mem_flatMap.mpr ⟨c, hc, ht⟩)

#print axioms Raw.conserved
#print axioms Raw.valid
#print axioms Raw.replacement
#print axioms Raw.mixed
#print axioms Step.move
#print axioms evolution
#print axioms peak_bound

end CCV.Four
