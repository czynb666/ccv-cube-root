import CCV.MixedDigits.Labels

namespace CCV.MixedDigits.Labels
open IndexExpr
open Encoding.Extra.Mixed (Record)
open Slots.Mix (Node)
variable {k v z : Nat} {s : Registers.Bank v}

/-- Natural semantics of the bounded postorder templates. -/
def layout (tag a b x y start : Nat) :=
  (blocks (Form.const a) (Form.const b) (Form.const x) (Form.const y) (Form.const start) tag).map
    (mean 0 Fin.elim0)

private theorem cases16 {p : Nat → Prop} (t : Nat) (h : ∀ j, 16 ≤ j → p j)
    (h0 : p 0) (h1 : p 1) (h2 : p 2) (h3 : p 3) (h4 : p 4) (h5 : p 5) (h6 : p 6) (h7 : p 7)
    (h8 : p 8) (h9 : p 9) (h10 : p 10) (h11 : p 11) (h12 : p 12) (h13 : p 13) (h14 : p 14)
    (h15 : p 15) : p t := by
  by_cases ht : 16 ≤ t
  · exact h _ ht
  have he : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 ∨ t=7 ∨ t=8 ∨ t=9 ∨ t=10 ∨ t=11 ∨
      t=12 ∨ t=13 ∨ t=14 ∨ t=15 := by omega
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

theorem blocks_eval (tag : Nat) (a b x y start : Form v) :
    (blocks a b x y start tag).map (mean z s) =
      layout tag (a.val z s) (b.val z s) (x.val z s) (y.val z s) (start.val z s) := by
  apply cases16 tag
  · intro i hi; obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [Nat.add_comm 16]; rfl
  all_goals rfl

theorem layout_large {tag : Nat} (h : 16 ≤ tag) (a b x y start : Nat) :
    layout tag a b x y start = [] := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm 16]; rfl

def localRows (x y : Fin (k+1)) (r : Record (k+1)) (l h : Nat) (c : Bool) (start : Nat)
    (p q : Option Nat) : List (Node (k+1)) :=
  let f := fun i : Fin (k+1) =>
    let a := if i = x then l else if i = y then h else 0
    if ha : a < k+1 then (⟨a,ha⟩ : Fin (k+1)) else 0
  let g := if r.tag = 12 then Model.Gate.perm f r.p
           else (Encoding.Extra.Mixed.blank r).parse.getD .pad
  let port := fun a => if g.refs[0]? = some a then p else q
  MixedInput.Local.block port (Lift.Mixed.emit (fun _ => c) g) start

def norm (n t a b : Nat) (c : Bool) :=
  if t = 1 then (if c then 3 else 2) else
  if t = 10 then (if a < n then t else 0) else
  if t = 14 then (if a < n ∧ b < n then t else 0) else
  if t = 15 then (if a < n then t else 0) else t

def clip (n a : Nat) := if a < n then a else 0

theorem local_perm (x y : Fin (k+1)) (u w a b l h : Nat) (c : Bool) (start : Nat)
    (p q : Option Nat) :
    (localRows x y { tag := 12, p := u, q := w, a, b } l h c start p q).map (view x y) =
      [⟨4, p.getD 0, 0, clip (k+1) l, clip (k+1) (if y.val = x.val then l else h)⟩] := by
  let f := fun i : Fin (k+1) =>
    let t := if i = x then l else if i = y then h else 0
    if ht : t < k+1 then (⟨t,ht⟩ : Fin (k+1)) else 0
  have he : localRows x y {tag := 12, p := u, q := w, a, b} l h c start p q =
      [.un (.lin (.perm f)) (p.getD 0)] := by
    change ([.un (.lin (.perm f)) ((if some u = some u then p else q).getD 0)] : List (Node (k+1))) = _
    rw [ite_eq_left rfl]
  have hx : (f x).val = clip (k+1) l := by
    simp only [f, ite_true, clip]; split <;> rfl
  have hy : (f y).val = clip (k+1) (if y.val = x.val then l else h) := by
    simp only [f, ite_true, ← Fin.ext_iff, clip]; split <;> split <;> rfl
  rw [he, List.map_cons, view, hx, hy]; rfl

set_option maxHeartbeats 800000 in
theorem layout_eq (x y : Fin (k+1)) (t u w a b l h : Nat) (c : Bool) (start : Nat)
    (p q : Option Nat) :
    (localRows x y {tag := t, p := u, q := w, a, b} l h c start p q).map (view x y) =
      layout (norm (k+1) t a b c) (p.getD 0) (if u = w then p.getD 0 else q.getD 0)
        (if t = 12 then clip (k+1) l else a)
        (if t = 12 then clip (k+1) (if y.val = x.val then l else h) else b) start := by
  let port := fun r => if some u = some r then p else q
  have eq₁ : p.getD 0 = (port u).getD 0 := by simp [port]
  have eq₂ : (if u = w then p.getD 0 else q.getD 0) = (port w).getD 0 := by
    by_cases he : u = w <;> simp [port, he]
  apply cases16 t
  · intro i hi
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [Nat.add_comm 16]; rfl
  · rfl
  · cases c <;> rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rw [eq₁]; rfl
  · rw [eq₂,eq₁]; rfl
  · rfl
  · rfl
  · by_cases ha : a < k+1 <;> simp [localRows, Encoding.Extra.Mixed.blank, Record.parse,
      norm, ha] <;> rfl
  · rw [eq₁]; rfl
  · exact local_perm ..
  · rw [eq₂,eq₁]; rfl
  · rw [eq₂,eq₁]
    by_cases ha : a < k+1 ∧ b < k+1 <;>
      simp [localRows, Encoding.Extra.Mixed.blank, Record.parse, norm, ha] <;> rfl
  · rw [eq₁]
    by_cases ha : a < k+1 <;> simp [localRows, Encoding.Extra.Mixed.blank, Record.parse,
      norm, ha] <;> rfl

#print axioms blocks_eval
#print axioms layout_eq
end CCV.MixedDigits.Labels
