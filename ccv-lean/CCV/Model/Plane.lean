import Init

namespace CCV.Model

/-- The plane wire alphabet. Atom labels use zero-based `Fin N`. -/
inductive Plane (N : Nat) where
  | bot
  | atom (i : Fin N)
  | top
  deriving DecidableEq

namespace Plane

variable {N : Nat}

/- Stable gate interface. The pack validity check `i ≠ j` and the permutation
   table check are separate from evaluation, which is total. -/

def meet : Plane N → Plane N → Plane N
  | .bot, _ => .bot
  | .top, u => u
  | .atom _, .bot => .bot
  | .atom i, .top => .atom i
  | .atom i, .atom j => if i = j then .atom i else .bot

def join : Plane N → Plane N → Plane N
  | .bot, u => u
  | .top, _ => .top
  | .atom _, .top => .top
  | .atom i, .bot => .atom i
  | .atom i, .atom j => if i = j then .atom i else .top

def dual : Plane N → Plane N
  | .bot => .top
  | .atom i => .atom i
  | .top => .bot

def permute (f : Fin N → Fin N) (u : Plane N) : Plane N :=
  match u with
  | .bot => .bot
  | .atom i => .atom (f i)
  | .top => .top

def pack (i j : Fin N) (b c : Bool) : Plane N :=
  join (if b then atom i else bot) (if c then atom j else bot)

def split (i : Fin N) (u : Plane N) : Bool × Bool :=
  match u with
  | .bot => (false, false)
  | .atom j => if i = j then (true, false) else (false, true)
  | .top => (true, true)

/- Order is specified independently of both comparator outputs. -/

instance : LE (Plane N) := ⟨fun u v => u = bot ∨ v = top ∨ u = v⟩

instance (u v : Plane N) : Decidable (u ≤ v) :=
  inferInstanceAs (Decidable (u = bot ∨ v = top ∨ u = v))

theorem le_iff (u v : Plane N) : u ≤ v ↔ u = bot ∨ v = top ∨ u = v := Iff.rfl

@[simp] theorem le_refl (u : Plane N) : u ≤ u := Or.inr (Or.inr rfl)

theorem le_trans {u v w : Plane N} (huv : u ≤ v) (hvw : v ≤ w) : u ≤ w := by
  simp only [le_iff] at *
  grind

theorem le_antisymm {u v : Plane N} (huv : u ≤ v) (hvu : v ≤ u) : u = v := by
  simp only [le_iff] at *
  grind

instance : Std.IsPartialOrder (Plane N) where
  le_refl := le_refl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ := le_antisymm

@[simp] theorem bot_le (u : Plane N) : bot ≤ u := Or.inl rfl
@[simp] theorem le_top (u : Plane N) : u ≤ top := Or.inr (Or.inl rfl)

@[simp] theorem le_bot_iff (u : Plane N) : u ≤ bot ↔ u = bot := by simp [le_iff]
@[simp] theorem top_le_iff (u : Plane N) : top ≤ u ↔ u = top := by
  simp [le_iff, eq_comm]

@[simp] theorem atom_le_atom_iff (i j : Fin N) : atom i ≤ atom j ↔ i = j := by
  simp [le_iff]

@[simp] theorem le_meet_iff (w u v : Plane N) : w ≤ meet u v ↔ w ≤ u ∧ w ≤ v := by
  cases u <;> cases v <;> cases w <;> simp [meet, le_iff] <;> grind

@[simp] theorem join_le_iff (u v w : Plane N) : join u v ≤ w ↔ u ≤ w ∧ v ≤ w := by
  cases u <;> cases v <;> cases w <;> simp [join, le_iff] <;> grind

theorem meet_le_left (u v : Plane N) : meet u v ≤ u :=
  ((le_meet_iff _ u v).mp (le_refl _)).1

theorem meet_le_right (u v : Plane N) : meet u v ≤ v :=
  ((le_meet_iff _ u v).mp (le_refl _)).2

theorem le_join_left (u v : Plane N) : u ≤ join u v :=
  ((join_le_iff u v _).mp (le_refl _)).1

theorem le_join_right (u v : Plane N) : v ≤ join u v :=
  ((join_le_iff u v _).mp (le_refl _)).2

theorem meet_mono {u v u' v' : Plane N} (hu : u ≤ u') (hv : v ≤ v') :
    meet u v ≤ meet u' v' :=
  (le_meet_iff ..).mpr ⟨le_trans (meet_le_left ..) hu, le_trans (meet_le_right ..) hv⟩

theorem join_mono {u v u' v' : Plane N} (hu : u ≤ u') (hv : v ≤ v') :
    join u v ≤ join u' v' :=
  (join_le_iff ..).mpr ⟨le_trans hu (le_join_left ..), le_trans hv (le_join_right ..)⟩

private theorem lower_ext {u v : Plane N} (h : ∀ w, w ≤ u ↔ w ≤ v) : u = v :=
  le_antisymm ((h u).mp (le_refl u)) ((h v).mpr (le_refl v))

private theorem upper_ext {u v : Plane N} (h : ∀ w, u ≤ w ↔ v ≤ w) : u = v :=
  le_antisymm ((h v).mpr (le_refl v)) ((h u).mp (le_refl u))

theorem meet_comm (u v : Plane N) : meet u v = meet v u := by
  apply lower_ext; intro w; simp [and_comm]

theorem join_comm (u v : Plane N) : join u v = join v u := by
  apply upper_ext; intro w; simp [and_comm]

theorem meet_assoc (u v w : Plane N) : meet (meet u v) w = meet u (meet v w) := by
  apply lower_ext; intro x; simp [and_assoc]

theorem join_assoc (u v w : Plane N) : join (join u v) w = join u (join v w) := by
  apply upper_ext; intro x; simp [and_assoc]

@[simp] theorem meet_self (u : Plane N) : meet u u = u := by
  apply lower_ext; intro w; simp

@[simp] theorem join_self (u : Plane N) : join u u = u := by
  apply upper_ext; intro w; simp

@[simp] theorem meet_join (u v : Plane N) : meet u (join u v) = u :=
  le_antisymm (meet_le_left ..) ((le_meet_iff ..).mpr ⟨le_refl _, le_join_left ..⟩)

@[simp] theorem join_meet (u v : Plane N) : join u (meet u v) = u :=
  le_antisymm ((join_le_iff ..).mpr ⟨le_refl _, meet_le_left ..⟩) (le_join_left ..)

theorem meet_atom_of_ne {i j : Fin N} (h : i ≠ j) : meet (atom i) (atom j) = bot := by
  simp [meet, h]

theorem join_atom_of_ne {i j : Fin N} (h : i ≠ j) : join (atom i) (atom j) = top := by
  simp [join, h]

/- Arbitrary directions, including values that did not arise from a pack. -/

theorem split_spec (i : Fin N) (u : Plane N) :
    split i u = (decide (atom i ≤ u), decide (¬ u ≤ atom i)) := by
  cases u with
  | bot => simp [split]
  | top => simp [split]
  | atom j =>
    by_cases h : i = j
    · subst j; simp [split]
    · simp [split, h, Ne.symm h]

@[simp] theorem split_fst_iff (i : Fin N) (u : Plane N) :
    (split i u).1 = true ↔ atom i ≤ u := by rw [split_spec]; simp

@[simp] theorem split_snd_iff (i : Fin N) (u : Plane N) :
    (split i u).2 = true ↔ ¬ u ≤ atom i := by rw [split_spec]; simp

theorem split_mono (i : Fin N) {u v : Plane N} (h : u ≤ v) :
    (split i u).1 ≤ (split i v).1 ∧ (split i u).2 ≤ (split i v).2 := by
  rcases (le_iff u v).mp h with rfl | rfl | rfl <;> simp [split]

theorem pack_comm (i j : Fin N) (b c : Bool) : pack i j b c = pack j i c b :=
  join_comm ..

private theorem optional_mono (i : Fin N) {b b' : Bool} (h : b ≤ b') :
    (if b then atom i else bot) ≤ (if b' then atom i else bot) := by
  cases b <;> cases b' <;> simp
  exact (by decide : ¬ true ≤ false) h

theorem pack_mono (i j : Fin N) {b c b' c' : Bool} (hb : b ≤ b') (hc : c ≤ c') :
    pack i j b c ≤ pack i j b' c' :=
  join_mono (optional_mono i hb) (optional_mono j hc)

@[simp] theorem split_pack {i j : Fin N} (hij : i ≠ j) (b c : Bool) :
    split i (pack i j b c) = (b, c) := by
  cases b <;> cases c <;> simp [split, pack, join, hij]

theorem split_pack_right {i j : Fin N} (hij : i ≠ j) (b c : Bool) :
    split j (pack i j b c) = (c, b) := by
  rw [pack_comm, split_pack (Ne.symm hij)]

theorem split_pack_other {i j k : Fin N} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j)
    (b c : Bool) : split k (pack i j b c) = (b && c, b || c) := by
  cases b <;> cases c <;> simp [split, pack, join, hij, hki, hkj]

theorem split_pack_at {i j : Fin N} (hij : i ≠ j) (k : Fin N) (b c : Bool) :
    split k (pack i j b c) =
      if k = i then (b, c) else if k = j then (c, b) else (b && c, b || c) := by
  by_cases hki : k = i
  · subst k; simp [split_pack hij]
  by_cases hkj : k = j
  · subst k; simp [hki, split_pack_right hij]
  · simp [hki, hkj, split_pack_other hij hki hkj]

theorem split_pack_iff (i j : Fin N) :
    (∀ b c, split i (pack i j b c) = (b, c)) ↔ i ≠ j := by
  refine ⟨fun h he => ?_, split_pack⟩
  subst j
  have := h false true
  simp [pack, join, split] at this

theorem split_pack_at_iff (i j k : Fin N) :
    (∀ b c, split k (pack i j b c) = (b, c)) ↔ k = i ∧ i ≠ j := by
  constructor
  · intro h
    by_cases hki : k = i
    · subst k; exact ⟨rfl, (split_pack_iff i j).mp h⟩
    · simpa [pack, join, split, hki] using h true false
  · rintro ⟨rfl, hij⟩; exact split_pack hij

theorem pack_le_pack_iff {i j : Fin N} (hij : i ≠ j) (b c b' c' : Bool) :
    pack i j b c ≤ pack i j b' c' ↔ b ≤ b' ∧ c ≤ c' := by
  refine ⟨fun h => ?_, fun h => pack_mono i j h.1 h.2⟩
  simpa only [split_pack hij] using split_mono i h

theorem pack_eq_pack_iff {i j : Fin N} (hij : i ≠ j) (b c b' c' : Bool) :
    pack i j b c = pack i j b' c' ↔ b = b' ∧ c = c' := by
  constructor
  · intro h
    simpa [split_pack hij] using congrArg (split i) h
  · rintro ⟨rfl, rfl⟩; rfl

theorem meet_pack {i j : Fin N} (hij : i ≠ j) (b c b' c' : Bool) :
    meet (pack i j b c) (pack i j b' c') = pack i j (b && b') (c && c') := by
  cases b <;> cases c <;> cases b' <;> cases c' <;>
    simp [pack, join, meet, hij, Ne.symm hij]

theorem join_pack {i j : Fin N} (hij : i ≠ j) (b c b' c' : Bool) :
    join (pack i j b c) (pack i j b' c') = pack i j (b || b') (c || c') := by
  cases b <;> cases c <;> cases b' <;> cases c' <;>
    simp [pack, join, hij, Ne.symm hij]

/-- Repacking fixes precisely the four-element sublattice selected by the labels. -/
theorem pack_split_iff {i j : Fin N} (hij : i ≠ j) (u : Plane N) :
    pack i j (split i u).1 (split i u).2 = u ↔
      u = bot ∨ u = atom i ∨ u = atom j ∨ u = top := by
  cases u with
  | bot => simp [split, pack, join]
  | top => simp [split, pack, join, hij]
  | atom k =>
    by_cases h : i = k
    · subst k; simp [split, pack, join]
    · simp [split, pack, join, h, eq_comm]

theorem pack_split_all_iff {i j : Fin N} (hij : i ≠ j) :
    (∀ u, pack i j (split i u).1 (split i u).2 = u) ↔ (∀ k, k = i ∨ k = j) := by
  constructor
  · intro h k
    simpa [pack_split_iff hij] using h (atom k)
  · intro h u
    cases u <;> simp [pack_split_iff hij, h]

theorem not_pack_split_all (hN : 3 ≤ N) {i j : Fin N} (hij : i ≠ j) :
    ¬ ∀ u, pack i j (split i u).1 (split i u).2 = u := by
  rw [pack_split_all_iff hij]
  intro h
  have hv (n : Nat) (hn : n < N) : n = i.val ∨ n = j.val :=
    (h ⟨n, hn⟩).imp (congrArg Fin.val) (congrArg Fin.val)
  have h0 := hv 0 (by omega)
  have h1 := hv 1 (by omega)
  have h2 := hv 2 (by omega)
  omega

/- Duality fixes each atom, so on two bits it complements and swaps. -/

@[simp] theorem dual_dual (u : Plane N) : dual (dual u) = u := by cases u <;> rfl

@[simp] theorem dual_le_dual_iff (u v : Plane N) : dual u ≤ dual v ↔ v ≤ u := by
  cases u <;> cases v <;> simp [dual, le_iff, eq_comm]

theorem dual_meet (u v : Plane N) : dual (meet u v) = join (dual u) (dual v) := by
  cases u <;> cases v <;> simp [dual, meet, join]
  rename_i i j
  by_cases h : i = j <;> simp [h]

theorem dual_join (u v : Plane N) : dual (join u v) = meet (dual u) (dual v) := by
  simpa using congrArg dual (dual_meet (dual u) (dual v)).symm

theorem dual_pack {i j : Fin N} (hij : i ≠ j) (b c : Bool) :
    dual (pack i j b c) = pack i j (!c) (!b) := by
  cases b <;> cases c <;> simp [dual, pack, join, hij]

theorem split_dual (i : Fin N) (u : Plane N) :
    split i (dual u) = (!(split i u).2, !(split i u).1) := by
  cases u <;> simp [split, dual] <;> split <;> rfl

/- Relabeling. The evaluator accepts any table as data; the laws below
   use only the part of the permutation hypothesis that each law needs. -/

@[simp] theorem permute_id (u : Plane N) : permute id u = u := by cases u <;> rfl

theorem permute_comp (f g : Fin N → Fin N) (u : Plane N) :
    permute f (permute g u) = permute (f ∘ g) u := by cases u <;> rfl

theorem permute_inverse {f g : Fin N → Fin N} (h : ∀ i, g (f i) = i) (u : Plane N) :
    permute g (permute f u) = u := by cases u <;> simp [permute, h]

theorem permute_dual (f : Fin N → Fin N) (u : Plane N) :
    permute f (dual u) = dual (permute f u) := by cases u <;> rfl

theorem permute_mono (f : Fin N → Fin N) {u v : Plane N} (h : u ≤ v) :
    permute f u ≤ permute f v := by
  rcases (le_iff u v).mp h with rfl | rfl | rfl <;> simp [permute]

variable {f : Fin N → Fin N}

private theorem label_eq_iff (hf : Function.Injective f) (i j : Fin N) :
    f i = f j ↔ i = j := ⟨fun h => hf h, congrArg f⟩

theorem permute_injective (hf : Function.Injective f) : Function.Injective (permute f) := by
  intro u v
  cases u <;> cases v <;> simp [permute, label_eq_iff hf]

theorem permute_surjective (hf : ∀ j, ∃ i, f i = j) (u : Plane N) :
    ∃ v, permute f v = u := by
  cases u with
  | bot => exact ⟨bot, rfl⟩
  | top => exact ⟨top, rfl⟩
  | atom j =>
    obtain ⟨i, rfl⟩ := hf j
    exact ⟨atom i, rfl⟩

theorem permute_le_permute_iff (hf : Function.Injective f) (u v : Plane N) :
    permute f u ≤ permute f v ↔ u ≤ v := by
  cases u <;> cases v <;> simp [le_iff, permute, label_eq_iff hf]

theorem permute_meet (hf : Function.Injective f) (u v : Plane N) :
    permute f (meet u v) = meet (permute f u) (permute f v) := by
  cases u <;> cases v <;> simp [permute, meet, label_eq_iff hf]
  rename_i i j
  by_cases h : i = j <;> simp [h]

theorem permute_join (hf : Function.Injective f) (u v : Plane N) :
    permute f (join u v) = join (permute f u) (permute f v) := by
  cases u <;> cases v <;> simp [permute, join, label_eq_iff hf]
  rename_i i j
  by_cases h : i = j <;> simp [h]

theorem permute_pack (hf : Function.Injective f) (i j : Fin N) (b c : Bool) :
    permute f (pack i j b c) = pack (f i) (f j) b c := by
  unfold pack
  rw [permute_join hf]
  cases b <;> cases c <;> rfl

theorem split_permute (hf : Function.Injective f) (i : Fin N) (u : Plane N) :
    split (f i) (permute f u) = split i u := by
  cases u <;> simp [permute, split, label_eq_iff hf]

/- Rank conservation on the two kinds of wires. -/

def rank : Plane N → Nat
  | .bot => 0
  | .atom _ => 1
  | .top => 2

theorem rank_le_two (u : Plane N) : rank u ≤ 2 := by cases u <;> simp [rank]

theorem rank_mono {u v : Plane N} (h : u ≤ v) : rank u ≤ rank v := by
  rcases (le_iff u v).mp h with rfl | rfl | rfl
  · exact Nat.zero_le _
  · exact rank_le_two _
  · exact Nat.le_refl _

theorem rank_lt_of_le_of_ne {u v : Plane N} (h : u ≤ v) (hne : u ≠ v) : rank u < rank v := by
  cases u <;> cases v <;> simp_all [le_iff, rank]

theorem rank_meet_add_rank_join (u v : Plane N) :
    rank (meet u v) + rank (join u v) = rank u + rank v := by
  cases u <;> cases v <;> simp [rank, meet, join]
  rename_i i j
  by_cases h : i = j <;> simp [h]

theorem rank_dual (u : Plane N) : rank (dual u) + rank u = 2 := by cases u <;> rfl

@[simp] theorem rank_permute (f : Fin N → Fin N) (u : Plane N) :
    rank (permute f u) = rank u := by cases u <;> rfl

theorem rank_pack {i j : Fin N} (hij : i ≠ j) (b c : Bool) :
    rank (pack i j b c) = b.toNat + c.toNat := by
  cases b <;> cases c <;> simp [pack, join, hij, rank]

theorem rank_split (i : Fin N) (u : Plane N) :
    (split i u).1.toNat + (split i u).2.toNat = rank u := by
  cases u <;> simp [split, rank] <;> split <;> rfl

/-- A single split can forget a label, but all directions together separate values. -/
theorem eq_iff_forall_split (hN : 0 < N) (u v : Plane N) :
    u = v ↔ ∀ i, split i u = split i v := by
  refine ⟨by rintro rfl i; rfl, fun h => ?_⟩
  let a : Fin N := ⟨0, hN⟩
  have hr : rank u = rank v := by rw [← rank_split a u, h a, rank_split]
  cases u <;> cases v <;> simp [rank] at hr ⊢
  rename_i i j
  by_cases hij : i = j
  · exact hij
  · simpa [split, hij] using h i

/-- Rank formula for distance in the undirected cover graph (for `0 < N`). -/
def dist (u v : Plane N) : Nat := rank u + rank v - 2 * rank (meet u v)

def bitDist (b c : Bool) : Nat := if b = c then 0 else 1

theorem dist_add_twice_meet (u v : Plane N) :
    dist u v + 2 * rank (meet u v) = rank u + rank v := by
  have := rank_mono (meet_le_left u v)
  have := rank_mono (meet_le_right u v)
  unfold dist
  omega

@[simp] theorem dist_self (u : Plane N) : dist u u = 0 := by
  rw [dist, meet_self]; omega

theorem dist_comm (u v : Plane N) : dist u v = dist v u := by
  rw [dist, dist, meet_comm, Nat.add_comm (rank u)]

theorem dist_le_two (u v : Plane N) : dist u v ≤ 2 := by
  have := rank_meet_add_rank_join u v
  have := rank_le_two (join u v)
  have := dist_add_twice_meet u v
  omega

@[simp] theorem dist_eq_zero_iff (u v : Plane N) : dist u v = 0 ↔ u = v := by
  refine ⟨fun h => ?_, by rintro rfl; exact dist_self _⟩
  have := dist_add_twice_meet u v
  have hu := meet_le_left u v
  have hv := meet_le_right u v
  have := rank_mono hu
  have := rank_mono hv
  by_cases eu : meet u v = u
  · by_cases ev : meet u v = v
    · exact eu.symm.trans ev
    · have := rank_lt_of_le_of_ne hv ev; omega
  · have := rank_lt_of_le_of_ne hu eu; omega

theorem dist_triangle (u v w : Plane N) : dist u w ≤ dist u v + dist v w := by
  by_cases huv : u = v
  · subst u; simp
  by_cases hvw : v = w
  · subst w; simp
  have := mt (dist_eq_zero_iff u v).mp huv
  have := mt (dist_eq_zero_iff v w).mp hvw
  have := dist_le_two u w
  omega

/-- `v` covers `u` in the order, independently of the rank formula. -/
def Cover (u v : Plane N) : Prop :=
  u ≤ v ∧ u ≠ v ∧ ∀ w, u ≤ w → w ≤ v → w = u ∨ w = v

theorem cover_iff_rank (hN : 0 < N) (u v : Plane N) :
    Cover u v ↔ u ≤ v ∧ rank v = rank u + 1 := by
  constructor
  · rintro ⟨h, hn, hc⟩
    refine ⟨h, ?_⟩
    have := rank_lt_of_le_of_ne h hn
    have := rank_le_two v
    by_cases hr : rank v = rank u + 1
    · exact hr
    have hb : rank u = 0 := by omega
    have ht : rank v = 2 := by omega
    have hu : u = bot := by cases u <;> simp [rank] at hb ⊢
    have hv : v = top := by cases v <;> simp [rank] at ht ⊢
    subst u; subst v
    have := hc (atom ⟨0, hN⟩) (bot_le _) (le_top _)
    simp at this
  · rintro ⟨h, hr⟩
    refine ⟨h, fun he => ?_, fun w huw hwv => ?_⟩
    · subst v; omega
    by_cases hu : w = u
    · exact Or.inl hu
    by_cases hv : w = v
    · exact Or.inr hv
    have := rank_lt_of_le_of_ne huw (Ne.symm hu)
    have := rank_lt_of_le_of_ne hwv hv
    omega

theorem dist_eq_one_iff (hN : 0 < N) (u v : Plane N) :
    dist u v = 1 ↔ Cover u v ∨ Cover v u := by
  rw [cover_iff_rank hN, cover_iff_rank hN]
  cases u <;> cases v <;> simp [dist, le_iff, rank, meet]
  rename_i i j
  by_cases h : i = j <;> simp [h]

inductive Walk : Plane N → Plane N → Nat → Prop where
  | refl (u : Plane N) : Walk u u 0
  | step {u v w : Plane N} {k : Nat} (edge : Cover u v ∨ Cover v u)
      (tail : Walk v w k) : Walk u w (k + 1)

theorem Walk.bound (hN : 0 < N) {u v : Plane N} {k : Nat} (p : Walk u v k) :
    dist u v ≤ k := by
  induction p with
  | refl => simp
  | @step u v w k edge _ ih =>
    have := (dist_eq_one_iff hN u v).mpr edge
    have := dist_triangle u v w
    omega

theorem dist_shortest (hN : 0 < N) (u v : Plane N) :
    Walk u v (dist u v) ∧ ∀ k, Walk u v k → dist u v ≤ k := by
  refine ⟨?_, fun _ p => p.bound hN⟩
  by_cases h0 : dist u v = 0
  · rw [h0, (dist_eq_zero_iff u v).mp h0]; exact .refl _
  by_cases h1 : dist u v = 1
  · rw [h1]; exact .step ((dist_eq_one_iff hN u v).mp h1) (.refl _)
  have h2 : dist u v = 2 := by have := dist_le_two u v; omega
  have mid : ∃ w, dist u w = 1 ∧ dist w v = 1 := by
    cases u <;> cases v <;> simp [dist, rank, meet] at h2
    · exact ⟨atom ⟨0, hN⟩, rfl, rfl⟩
    · exact ⟨bot, rfl, rfl⟩
    · exact ⟨atom ⟨0, hN⟩, rfl, rfl⟩
  obtain ⟨w, hu, hv⟩ := mid
  rw [h2]
  exact .step ((dist_eq_one_iff hN u w).mp hu)
    (.step ((dist_eq_one_iff hN w v).mp hv) (.refl _))

theorem dist_dual (u v : Plane N) : dist (dual u) (dual v) = dist u v := by
  have h := dist_add_twice_meet (dual u) (dual v)
  rw [← dual_join] at h
  have := rank_dual u
  have := rank_dual v
  have := rank_dual (join u v)
  have := rank_meet_add_rank_join u v
  have := dist_add_twice_meet u v
  omega

theorem dist_permute (hf : Function.Injective f) (u v : Plane N) :
    dist (permute f u) (permute f v) = dist u v := by
  simp only [dist, ← permute_meet hf, rank_permute]

theorem dist_pack {i j : Fin N} (hij : i ≠ j) (b c b' c' : Bool) :
    dist (pack i j b c) (pack i j b' c') = bitDist b b' + bitDist c c' := by
  simp only [dist, meet_pack hij, rank_pack hij]
  cases b <;> cases c <;> cases b' <;> cases c' <;> rfl

private theorem bitDist_bound {x y z : Bool} (hx : z ≤ x) (hy : z ≤ y) :
    bitDist x y + 2 * z.toNat ≤ x.toNat + y.toNat := by
  revert x y z
  decide

theorem split_nonexpansive (i : Fin N) (u v : Plane N) :
    bitDist (split i u).1 (split i v).1 + bitDist (split i u).2 (split i v).2 ≤ dist u v := by
  obtain ⟨hu, hu'⟩ := split_mono i (meet_le_left u v)
  obtain ⟨hv, hv'⟩ := split_mono i (meet_le_right u v)
  have := bitDist_bound hu hv
  have := bitDist_bound hu' hv'
  have := rank_split i u
  have := rank_split i v
  have := rank_split i (meet u v)
  have := dist_add_twice_meet u v
  omega

/-- Apply the comparator also to the componentwise meet of the two inputs.
    Both of those outputs are lower bounds, and their total rank is known. -/
theorem meet_join_nonexpansive (u v u' v' : Plane N) :
    dist (meet u v) (meet u' v') + dist (join u v) (join u' v') ≤ dist u u' + dist v v' := by
  have hm := rank_mono ((le_meet_iff ..).mpr
    ⟨meet_mono (meet_le_left u u') (meet_le_left v v'),
     meet_mono (meet_le_right u u') (meet_le_right v v')⟩)
  have hj := rank_mono ((le_meet_iff ..).mpr
    ⟨join_mono (meet_le_left u u') (meet_le_left v v'),
     join_mono (meet_le_right u u') (meet_le_right v v')⟩)
  have := rank_meet_add_rank_join (meet u u') (meet v v')
  have := rank_meet_add_rank_join u v
  have := rank_meet_add_rank_join u' v'
  have := dist_add_twice_meet (meet u v) (meet u' v')
  have := dist_add_twice_meet (join u v) (join u' v')
  have := dist_add_twice_meet u u'
  have := dist_add_twice_meet v v'
  omega

#print axioms le_antisymm
#print axioms le_trans
#print axioms le_meet_iff
#print axioms join_le_iff
#print axioms split_spec
#print axioms split_pack_at
#print axioms split_pack_at_iff
#print axioms pack_split_iff
#print axioms not_pack_split_all
#print axioms eq_iff_forall_split
#print axioms dual_meet
#print axioms split_dual
#print axioms permute_join
#print axioms split_permute
#print axioms rank_meet_add_rank_join
#print axioms dist_shortest
#print axioms dist_dual
#print axioms dist_permute
#print axioms dist_pack
#print axioms split_nonexpansive
#print axioms meet_join_nonexpansive

end Plane

end CCV.Model
