import Init

namespace CCV.Picks

structure Ranking (m : Nat) where
  goods : List (Fin m)
  nodup : goods.Nodup
  all : ∀ g, g ∈ goods
  length : goods.length = m

variable {m : Nat}

/-- The prefix strictly before the chosen entry consists of unavailable goods. -/
def First (r : Ranking m) (taken : Fin m → Prop) (g : Fin m) : Prop :=
  ¬ taken g ∧ ∃ pre post, r.goods = pre ++ g :: post ∧ ∀ a ∈ pre, taken a

def Taken (pick : Fin m → Fin m) (t g : Fin m) : Prop :=
  ∃ u, u < t ∧ pick u = g

def Draft (r : Fin m → Ranking m) (pick : Fin m → Fin m) : Prop :=
  ∀ t, First (r t) (Taken pick t) (pick t)

def left (t : Fin m) : Fin (m + m) := ⟨t.val, by omega⟩

def right (g : Fin m) : Fin (m + m) := ⟨m + g.val, by omega⟩

@[simp] theorem left_ne_right (t g : Fin m) : left t ≠ right g := by
  simp only [left, right, ne_eq, Fin.mk.injEq]
  omega

@[simp] theorem right_ne_left (g t : Fin m) : right g ≠ left t := (left_ne_right t g).symm

@[simp] theorem left_eq (s t : Fin m) : left s = left t ↔ s = t := by
  simp [left]
  exact ⟨Fin.ext, fun h => h ▸ rfl⟩

@[simp] theorem right_eq (g h : Fin m) : right g = right h ↔ g = h := by
  simp [right]
  exact ⟨Fin.ext, fun e => e ▸ rfl⟩

def row (t : Fin m) (xs : List (Fin m)) : List (Fin (m + m) × Fin (m + m)) :=
  xs.map (fun g => (left t, right g))

end CCV.Picks
