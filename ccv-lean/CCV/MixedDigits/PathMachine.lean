import CCV.MixedDigits.PathRow
import CCV.MixedDigits.Compile

namespace CCV.MixedDigits.Path
open IndexExpr Control
open MixedStatic (Field)
open MixedSchedule (pad variables)
open Slots.Mix (Node)
open MixedInput (inputs)

variable {v z k : Nat} {s : Registers.Bank v}

abbrev Candidate (k : Nat) := Option (Node (k+1))

def col : Field → Nat
  | .A r => r
  | _ => 0

def describe : Field → Candidate k → Label
  | .u, some (.src .high) => { tag := 1 }
  | .u, some (.src .low) => { tag := 2 }
  | .A r, some (.un (.lin o) _) => unaryLabel r o
  | .A _, some (.bin o _ _) => binaryLabel o
  | _, _ => { tag := 0 }

def parent (q : Candidate k) := match q with
  | some (.un _ a) | some (.bin _ a _) => a
  | _ => 0
def other (q : Candidate k) := match q with
  | some (.bin _ _ b) => b
  | _ => 0

theorem descriptor_fits (F : Field) (q : Candidate k) : (describe F q).Fits k := by
  unfold describe
  split
  · exact ⟨by decide, Nat.succ_pos _, Nat.succ_pos _⟩
  · exact ⟨by decide, Nat.succ_pos _, Nat.succ_pos _⟩
  · exact unary_fits ..
  · exact binary_fits ..
  · exact ⟨by decide, Nat.succ_pos _, Nat.succ_pos _⟩

def reader (K w t c r a b x y tag : Expr v) := dispatch (row K w t c r a b x y) tag 18

theorem reader_ok (F : Field) (q : Candidate k) {K r a b x y tag : Expr v} (w t c : Expr v)
    (hk : K.eval z s = k) (hr : r.eval z s = col F)
    (ha : a.eval z s = min (parent q) (col F+1)) (hb : b.eval z s = min (other q) (col F+1))
    (hx : x.eval z s = (describe F q).left) (hy : y.eval z s = (describe F q).right)
    (ht : tag.eval z s = (describe F q).tag) :
    Reads z s (reader K w t c r a b x y tag) (rowTerm (w.eval z s) (t.eval z s) (c.eval z s) F q) := by
  refine dispatch_ok (by rw [ht]; exact (descriptor_fits F q).1) ?_
  rw [ht]
  rw [← hr] at ha hb
  cases q with
  | none => cases F <;> exact zero
  | some u =>
    cases u with
    | src o =>
      cases F with
      | u =>
        cases o with
        | high => exact source_term K w t c r a b x y .high
        | low => exact source_term K w t c r a b x y .low
      | _ => exact zero
    | un o p =>
      cases o with
      | inv => cases F <;> exact zero
      | lin o =>
        cases F with
        | A l =>
          change r.eval z s = l at hr
          subst l
          exact unary_row hk w t c r o ha hx hy
        | _ => exact zero
    | bin o p q =>
      cases F with
      | A l =>
        change r.eval z s = l at hr
        subst l
        exact binary_row hk w t c r o ha hb hx hy
      | _ => exact zero

/-- No `j` or coefficient digit is present in the physical query. -/
def request (P p : Nat) (F : Field) (q : Candidate k) (d path : Nat) : Registers.Bank 11 :=
  let u := describe F q
  push k (push P (push p (push (col F) (push (min (parent q) (col F+1))
    (push (min (other q) (col F+1)) (push u.left (push u.right (push u.tag
      (push d (push path Control.empty))))))))))

def program : Expr 11 :=
  let K := Expr.var (0 : Fin 11)
  let w := ShortCode.width (.var 1)
  let stride := w*(K+1)
  let t := Expr.var 2 / stride
  let c := Expr.var 2 % stride % (K+1)
  reader K w t c (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8) (K+1) (.var 9) (.var 10)

theorem program_eval (L P p : Nat) (F : Field) (q : Candidate k) (d path : Nat) :
    program.eval L (request P p F q d path) = opcode (walk (flat P p F q) d path) := by
  let s := request P p F q d path
  let K := Expr.var (0 : Fin 11)
  let w : Expr 11 := ShortCode.width (.var 1)
  let t := Expr.var 2 / (w*(K+1))
  let c := Expr.var 2 % (w*(K+1)) % (K+1)
  have hw : w.eval L s = pad P := ShortCode.eval_width (.var 1) L s
  have ht : t.eval L s = p / (pad P*(k+1)) := by
    change p / (w.eval L s * (k+1)) = _; rw [hw]
  have hc : c.eval L s = p % (pad P*(k+1)) % (k+1) := by
    change p % (w.eval L s * (k+1)) % (k+1) = _; rw [hw]
  have h : Reads L s (reader K w t c (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8))
      (rowTerm (w.eval L s) (t.eval L s) (c.eval L s) F q) :=
    reader_ok F q w t c rfl rfl rfl rfl rfl rfl rfl
  rw [hw, ht, hc] at h
  exact h (K+1) (.var 9) (.var 10) rfl

theorem run (P p : Nat) (F : Field) (q : Candidate k) (d path : Nat)
    (hs : Short 40 z (request P p F q d path)) :
    Computes 40 program z (request P p F q d path) (opcode (walk (flat P p F q) d path)) := by
  rw [← program_eval z]
  exact computes _ hs

theorem request_short {P p d path : Nat} {F : Field} (m : Nat) (hP : 0 < P)
    (hp : p < variables P (k+1)) (hf : F.InRange (variables P (k+1)))
    (hd : d ≤ levels) (hu : path < (k+1)^d) (q : Candidate k) :
    Short 40 (inputs m P (k+1)) (request P p F q d path) := by
  let L := inputs m P (k+1)
  obtain ⟨hlen,_,hbound⟩ := MixedSchedule.Bounds.nonempty m (k+1) hP
  have hn : m + P + (k+1) ≤ L := hlen
  have hv : variables P (k+1)+2 ≤ (L+2)^40 :=
    Nat.le_trans hbound.vars.poly (Nat.pow_le_pow_right (by omega) (by decide))
  have hc : col F + 1 < (L+2)^40 := by
    cases F with
    | A r => change r < variables P (k+1) at hf; change r + 1 < _; omega
    | _ => change 0+1 < _; omega
  have hpath : path < (L+2)^40 := Nat.lt_of_lt_of_le hu (Nat.le_trans
    (Nat.pow_le_pow_right (Nat.succ_pos k) hd) (Nat.pow_le_pow_left (by omega) _))
  have hfix : 41 ≤ (L+2)^40 := Nat.le_trans (by decide : 41 ≤ 2^40)
    (Nat.pow_le_pow_left (by omega) _)
  have hL : L+2 ≤ (L+2)^40 := Nat.le_self_pow (by decide) _
  obtain ⟨ht,hx,hy⟩ := descriptor_fits F q
  unfold levels at hd
  change Short 40 L _
  unfold request
  repeat' first | exact short_empty _ _ | apply Short.push _ (by omega)

theorem job_opcode {P p d path : Nat} {F : Field} (m u : Nat) (hP : 0 < P)
    (hp : p < variables P (k+1)) (hf : F.InRange (variables P (k+1)))
    (hd : d ≤ levels) (hu : path < (k+1)^d) :
    let q := Dictionary.recover (F.probe k) (Fin.last k) (Dictionary.radix m P (k+1)) u
    Computes 40 program (inputs m P (k+1)) (request P p F q d path)
      (opcode (walk (job m P k p F u) d path)) :=
  run _ _ _ _ _ _ (request_short m hP hp hf hd hu _)

#print axioms reader_ok
#print axioms program_eval
#print axioms request_short
#print axioms job_opcode
end CCV.MixedDigits.Path
