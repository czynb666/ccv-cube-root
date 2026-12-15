import CCV.Four.Direction

namespace CCV.Four

open CCV.Model

theorem Conserved.replacement {xs ys zs : List Rat} (h : Conserved xs ys)
    (g : Growth ys zs) (lo : 0 < xs.length) (hi : xs.length ≤ 4) : Capacity.Replacement xs zs :=
  ⟨lo, hi, ys, h.products, g.paid⟩

private theorem interleave (p q s t : List Rat) :
    ((p ++ q) ++ (s ++ t)).Perm ((p ++ s) ++ (q ++ t)) := by
  simp only [List.append_assoc]
  apply List.Perm.append_left
  rw [← List.append_assoc, ← List.append_assoc]
  exact List.Perm.append_right _ List.perm_append_comm

structure Wire (n : Nat) where
  pos : Dir n
  neg : Dir n

namespace Wire

variable {n : Nat} {u v : Wire n}

def tag (u : Wire n) : Plane n := u.pos.tag
def losses (u : Wire n) := u.pos.losses ++ u.neg.losses

structure Valid (u : Wire n) : Prop where
  pos : u.pos.Valid
  neg : u.neg.Valid
  paired : u.neg.tag = u.pos.tag.dual

theorem length (h : u.Valid) : u.losses.length = 2 := by
  rw [losses, List.length_append, Dir.count, Dir.count, h.paired, Nat.add_comm, Plane.rank_dual]

theorem positive (h : u.Valid) : ∀ x ∈ u.losses, 0 < x := by
  intro x hx
  exact (List.mem_append.mp hx).elim (Dir.pos h.pos x) (Dir.pos h.neg x)

def lower (u v : Wire n) : Wire n := ⟨(u.pos.fork v.pos).1, (u.neg.fork v.neg).2⟩
def upper (u v : Wire n) : Wire n := ⟨(u.pos.fork v.pos).2, (u.neg.fork v.neg).1⟩

theorem fork_tags (u v : Wire n) :
    (u.lower v).tag = u.tag.meet v.tag ∧ (u.upper v).tag = u.tag.join v.tag :=
  Dir.fork_tags u.pos v.pos

theorem fork_valid (hn : 3 ≤ n) (hu : u.Valid) (hv : v.Valid) :
    (u.lower v).Valid ∧ (u.upper v).Valid := by
  obtain ⟨pm, pj⟩ := Dir.fork_valid hn hu.pos hv.pos
  obtain ⟨nm, nj⟩ := Dir.fork_valid hn hu.neg hv.neg
  obtain ⟨pm', pj'⟩ := Dir.fork_tags u.pos v.pos
  obtain ⟨nm', nj'⟩ := Dir.fork_tags u.neg v.neg
  refine ⟨⟨pm, nj, ?_⟩, ⟨pj, nm, ?_⟩⟩
  · simp only [lower, nj', pm', hu.paired, hv.paired, Plane.dual_meet]
  · simp only [upper, nm', pj', hu.paired, hv.paired, Plane.dual_join]

/-- Both input and output are in wire order. In the negative direction the
join of supports belongs to the *lower* semantic output. -/
theorem four (hn : 3 ≤ n) (hu : u.Valid) (hv : v.Valid) :
    Conserved (u.losses ++ v.losses) ((u.lower v).losses ++ (u.upper v).losses) := by
  have hp := Dir.fork_conserved hn hu.pos hv.pos
  have hq := Dir.fork_conserved hn hu.neg hv.neg
  have h := hp.append (hq.perm (.refl _) List.perm_append_comm)
  exact h.perm (interleave ..) (interleave ..)

theorem products (hn : 3 ≤ n) (hu : u.Valid) (hv : v.Valid) :
    Capacity.Products (u.losses ++ v.losses) ((u.lower v).losses ++ (u.upper v).losses) :=
  (four hn hu hv).products

theorem leading (hn : 3 ≤ n) (hu : u.Valid) (hv : v.Valid) {zs : List Rat}
    (p : ((u.lower v).losses ++ (u.upper v).losses).Perm zs) {k : Nat} (hk : k ≤ 4) :
    Capacity.product (zs.take k) ≤ Capacity.elem k (u.losses ++ v.losses) := by
  apply (four hn hu hv).leading p
  rw [List.length_append, length hu, length hv]; exact hk

def correct (u : Wire n) : Wire n := ⟨u.pos.bump 1, u.neg.bump (1 / sigma n)⟩

theorem correct_tag (u : Wire n) : u.correct.tag = u.tag := Dir.bump_tag _ _

theorem correct_spec (hn : 2 ≤ n) (hu : u.Valid) :
    u.correct.Valid ∧ Growth u.losses u.correct.losses := by
  obtain ⟨h1, h2⟩ := correction_size hn (t := 1 / sigma n) (.inr rfl)
  obtain ⟨hp, gp⟩ := Dir.bump_spec hn hu.pos (by decide : (0 : Rat) ≤ 1) (by decide)
  obtain ⟨hq, gq⟩ := Dir.bump_spec hn hu.neg (Rat.le_of_lt h1) h2
  exact ⟨⟨hp, hq, by simp only [correct, Dir.bump_tag, hu.paired]⟩, gp.append gq⟩

theorem fork_replacement (hn : 3 ≤ n) (hu : u.Valid) (hv : v.Valid) :
    (u.lower v).correct.Valid ∧ (u.upper v).correct.Valid ∧
    Capacity.Replacement (u.losses ++ v.losses)
      ((u.lower v).correct.losses ++ (u.upper v).correct.losses) := by
  obtain ⟨hm, hj⟩ := fork_valid hn hu hv
  obtain ⟨hlo, gm⟩ := correct_spec (by omega) hm
  obtain ⟨hhi, gj⟩ := correct_spec (by omega) hj
  have len : (u.losses ++ v.losses).length = 4 := by rw [List.length_append, length hu, length hv]
  exact ⟨hlo, hhi, (four hn hu hv).replacement (gm.append gj) (by omega) (by omega)⟩

def dual (u : Wire n) : Wire n := ⟨u.neg, u.pos⟩

theorem dual_spec (hu : u.Valid) :
    u.dual.Valid ∧ u.dual.tag = u.tag.dual ∧ Conserved u.losses u.dual.losses := by
  refine ⟨⟨hu.neg, hu.pos, ?_⟩, hu.paired, (Conserved.refl (positive hu)).perm
    (.refl _) List.perm_append_comm⟩
  simp only [dual, hu.paired, Plane.dual_dual]

theorem dual_replacement (hn : 2 ≤ n) (hu : u.Valid) :
    u.dual.correct.Valid ∧ Capacity.Replacement u.losses u.dual.correct.losses := by
  obtain ⟨hv, _, h⟩ := dual_spec hu
  obtain ⟨hv', g⟩ := correct_spec hn hv
  have := length hu
  exact ⟨hv', h.replacement g (by omega) (by omega)⟩

def relabel (f : Fin n → Fin n) (u : Wire n) : Wire n := ⟨u.pos.relabel f, u.neg.relabel f⟩

theorem relabel_spec {f : Fin n → Fin n} (hf : ((List.finRange n).map f).Nodup) (hu : u.Valid) :
    (u.relabel f).Valid ∧ (u.relabel f).tag = u.tag.permute f ∧ (u.relabel f).losses = u.losses := by
  obtain ⟨hp, ep, lp⟩ := Dir.relabel_spec hf hu.pos
  obtain ⟨hq, eq, lq⟩ := Dir.relabel_spec hf hu.neg
  refine ⟨⟨hp, hq, ?_⟩, ep, ?_⟩
  · simp only [relabel, ep, eq, hu.paired, Plane.permute_dual]
  · simp only [relabel, losses, lp, lq]

def initial : Plane n → Wire n
  | .bot => ⟨.empty, .full (uniform n (1 / sigma n))⟩
  | .atom i => ⟨.atom i 1, .atom i (1 / sigma n)⟩
  | .top => ⟨.full (uniform n 1), .empty⟩

theorem initial_spec (hn : 2 ≤ n) (tag : Plane n) :
    (initial tag).Valid ∧ (initial tag).tag = tag ∧ Capacity.Small (initial tag).losses := by
  cases tag with
  | bot =>
    obtain ⟨h, k⟩ := uniform_small hn (t := 1 / sigma n) (.inr rfl)
    exact ⟨⟨trivial, h, rfl⟩, rfl, k⟩
  | top =>
    obtain ⟨h, k⟩ := uniform_small hn (t := 1) (.inl rfl)
    exact ⟨⟨h, trivial, rfl⟩, rfl, k⟩
  | atom i =>
    obtain ⟨hp, h2⟩ := correction_size hn (t := 1 / sigma n) (.inr rfl)
    refine ⟨⟨show (0 : Rat) < 1 by decide, hp, rfl⟩, rfl, ?_⟩
    change Capacity.Small [1, 1 / sigma n]
    exact List.forall_mem_cons.mpr ⟨by decide, List.forall_mem_singleton.mpr ⟨Rat.le_of_lt hp, h2⟩⟩

#print axioms four
#print axioms products
#print axioms leading
#print axioms fork_replacement
#print axioms dual_replacement
#print axioms relabel_spec
#print axioms initial_spec

end Wire

end CCV.Four
