import CCV.Sharing.Poly

namespace CCV.Generator.Template

open CCV.Replay CCV.Sharing CCV.Words

/-- Symbols `0..d-1` are local gate offsets. A symbol `d+j` names
    external port `j`. The symbolic template is assembled only once. -/
def symbol (d : Nat) (e : Expr) (h t : Nat) := slot (d + ·) h e 0 t

def resolve (d b : Nat) (src : Bus) (j : Nat) := if j < d then b+j else src (j-d)

def link (d b : Nat) (src : Bus) : Gate → Gate
  | .lit v => .lit v
  | .bin op l r => .bin op (resolve d b src l) (resolve d b src r)
  | .inp _ => .lit false

def rename (a : Bus) : Expr → Expr
  | .lit v => .lit v
  | .var j => .var (a j)
  | .and l r => .and (rename a l) (rename a r)
  | .or l r => .or (rename a l) (rename a r)
  | .xor l r => .xor (rename a l) (rename a r)
  | .not l => .not (rename a l)

theorem rename_depth (a : Bus) (e : Expr) : (rename a e).depth = e.depth := by
  induction e <;> simp_all [rename, Expr.depth]

theorem rename_refs {a : Bus} {m : Nat} (ha : ∀ i, a i < m) (e : Expr) :
    Refs m (rename a e) := by
  induction e <;> simp_all [rename, Refs]

variable {d b off h : Nat} {src : Bus}

private theorem link_pad (g : Gate) (t : Nat) :
    link d b src (padGate h g t) = padGate h (link d b src g) t := by
  unfold padGate
  split <;> rfl

private theorem link_root (hf : off + slots h ≤ d) :
    resolve d b src (root off h) = root (b+off) h := by
  rw [resolve, ite_eq_left (Nat.lt_of_lt_of_le (root_lt _ _) hf), root, root, Nat.add_assoc]

private theorem link_node (hf : off + slots (h+1) ≤ d) {l r x y : Nat → Gate}
    (hl : ∀ i, link d b src (l i) = x i) (hr : ∀ i, link d b src (r i) = y i)
    (op : Op) (t : Nat) :
    link d b src (nodeGate h off op l r t) = nodeGate h (b+off) op x y t := by
  rw [slots_step] at hf
  unfold nodeGate
  split
  · exact hl _
  split
  · exact hr _
  rw [link, link_root (by omega), link_root (by omega), Nat.add_assoc b off]

private theorem relocate_aux (a wire : Bus) (hf : off + slots h ≤ d) (e : Expr) (t : Nat) :
    link d b (fun j => wire (a j)) (slot (d + ·) h e off t) =
      slot wire h (rename a e) (b+off) t := by
  have var (j : Nat) : resolve d b (fun j => wire (a j)) (d+j) = wire (a j) := by
    rw [resolve, ite_eq_right (by omega), Nat.add_sub_cancel_left]
  induction h generalizing e off t with
  | zero =>
    cases e <;> simp only [slot, rename, link_pad] <;> simp only [link, var]
  | succ h ih =>
    have left : off + slots h ≤ d := by rw [slots_step] at hf; omega
    have right : off + slots h + slots h ≤ d := by rw [slots_step] at hf; omega
    have hr (e : Expr) (i : Nat) :
        link d b (fun j => wire (a j)) (slot (d + ·) h e (off + slots h) i) =
          slot wire h (rename a e) (b+off+slots h) i := by
      rw [Nat.add_assoc]
      exact ih right e i
    cases e with
    | lit | var => simp only [slot, rename, link_pad] <;> simp only [link, var]
    | and l r => exact link_node hf (ih left l) (hr r) .and t
    | or l r => exact link_node hf (ih left l) (hr r) .or t
    | xor l r => exact link_node hf (ih left l) (hr r) .xor t
    | not l => exact link_node hf (ih left l) (hr l) .nand t

/-- Relocation is proved against the original Sharing allocator, including
    dummy leaves and both copies of a negation operand. -/
theorem relocate (a wire : Bus) (e : Expr) (b h t : Nat) :
    link (slots h) b (fun j => wire (a j)) (symbol (slots h) e h t) =
      slot wire h (rename a e) b t :=
  relocate_aux (off := 0) a wire (Nat.zero_add _ ▸ Nat.le_refl _) e t

#print axioms rename_refs
#print axioms relocate

end CCV.Generator.Template
