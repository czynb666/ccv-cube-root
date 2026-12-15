import CCV.Sharing.Core

namespace CCV.Sharing
open Words Replay

/-- A template reads *addresses*. Only the specification sees the old expressions. -/
inductive Models (v : Trace) (ρ : Env) (b d : Nat) (src : Bus) : Expr → Expr → Prop
  | lit (a : Bool) : Models v ρ b d src (.lit a) (.lit a)
  | var {i : Nat} {e : Expr} (h : Bit v ρ b d (src i) e) : Models v ρ b d src (.var i) e
  | and {l l' r r' : Expr} : Models v ρ b d src l l' → Models v ρ b d src r r' →
      Models v ρ b d src (.and l r) (.and l' r')
  | or {l l' r r' : Expr} : Models v ρ b d src l l' → Models v ρ b d src r r' →
      Models v ρ b d src (.or l r) (.or l' r')
  | xor {l l' r r' : Expr} : Models v ρ b d src l l' → Models v ρ b d src r r' →
      Models v ρ b d src (.xor l r) (.xor l' r')
  | not {l l' : Expr} : Models v ρ b d src l l' → Models v ρ b d src (.not l) (.not l')

def slots (h : Nat) : Nat := 2^(h+1) - 1

def root (b h : Nat) := b + (slots h - 1)

def padGate (h : Nat) (g : Gate) (i : Nat) : Gate :=
  if i = slots h - 1 then g else .lit false

/-- Postorder within a padded block. A query visits only the selected path. -/
def nodeGate (h b : Nat) (op : Op) (l r : Nat → Gate) (i : Nat) : Gate :=
  if i < slots h then l i else
  if i < slots h + slots h then r (i - slots h) else
  .bin op (root b h) (root (b + slots h) h)

def slot (src : Bus) : Nat → Expr → Nat → Nat → Gate
  | h, .lit c, _ => padGate h (.lit c)
  | h, .var j, _ => padGate h (.bin .and (src j) (src j))
  | 0, _, _ => fun _ => .lit false
  | h+1, .and l r, b => nodeGate h b .and (slot src h l b) (slot src h r (b + slots h))
  | h+1, .or l r, b => nodeGate h b .or (slot src h l b) (slot src h r (b + slots h))
  | h+1, .xor l r, b => nodeGate h b .xor (slot src h l b) (slot src h r (b + slots h))
  | h+1, .not l, b => nodeGate h b .nand (slot src h l b) (slot src h l (b + slots h))

def patch (h : Nat) (e : Expr) (src : Bus) : Build Nat := fun b =>
  ⟨slots h, slot src h e b, root b h⟩

def patches (w h : Nat) (x : Word) (src : Bus) : Build Bus :=
  parB w (slots h) (fun i => patch h (x i) src)

end CCV.Sharing
