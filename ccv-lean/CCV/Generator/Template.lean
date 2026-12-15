import CCV.Generator.Relocate
import CCV.Generator.Address
import CCV.Generator.Multiply

namespace CCV.Generator.Template

open CCV.Replay CCV.Sharing CCV.Words Address

/-- A static block of `d` gates for each logical bit. No run-time access to
    the expression or the logical bit's row and column is needed. -/
def localAddr (d off : Nat) : Cmd :=
  .seq (Multiply.mul d) (.seq Param.add (Unary.addConst off))

def pointer (d : Nat) (ports : Nat → Cmd) (off : Nat) : Cmd :=
  if off < d then localAddr d off else ports (off-d)

def emit (d : Nat) (ports : Nat → Cmd) : Gate → Prog
  | .lit v => literal v
  | .bin op l r => binary op (pointer d ports l) (pointer d ports r)
  | .inp _ => literal false

/-- `Division.route` enumerates exactly the static offsets `0,...,slots h-1`.
    `ports` is used to build fixed commands, never as a transition argument. -/
def code (h : Nat) (e : Expr) (ports : Nat → Cmd) : Prog :=
  let d := slots h
  segment false (.ret .inp) (Division.route d false fun t => emit d ports (symbol d e h t))

variable {d w S n u t h : Nat} {ports : Nat → Cmd} {src : Bus}

theorem localAddr_sends (hd : 0 < d) (hs : w + d ≤ S) (off : Nat) :
    Sends n w S (localAddr d off) u (n + u*d + off) := by
  rw [Nat.add_comm n, Nat.mul_comm u]
  exact Sends.seq (j := d*u) (fun _ => Multiply.mul_exec hd w u hs)
    ((Sends.add (by omega) false).seq (Sends.offset (by omega) off))

theorem pointer_sends (hd : 0 < d) (hs : w+d ≤ S)
    (hp : ∀ j, Sends n w S (ports j) u (src j)) (off : Nat) :
    Sends n w S (pointer d ports off) u (resolve d (n + u*d) src off) := by
  unfold resolve pointer
  split
  · exact localAddr_sends hd hs _
  · exact hp _

theorem emit_answers (hd : 0 < d) (hs : w+d ≤ S)
    (hp : ∀ j, Sends n w S (ports j) u (src j)) (g : Gate) :
    Answers n w S (emit d ports g) u (link d (n + u*d) src g) := by
  cases g with
  | lit | inp => exact Answers.literal (by omega) _
  | bin op l r => exact Answers.binary op (pointer_sends hd hs hp l) (pointer_sends hd hs hp r)

theorem input_answers (e : Expr) (hn : u < n) (hu : u < 2^w) (hs : w + slots h ≤ S) :
    Answers n w S (code h e ports) u (.inp u) := by
  have := slots_pos h
  exact Answers.low (by omega) hu hn (Answers.input (by omega))

theorem patch_answers (a wire : Bus) (e : Expr) (ht : t < slots h)
    (hu : n + (u * slots h + t) < 2^w) (hs : w + slots h ≤ S)
    (hp : ∀ j, Sends n w S (ports j) u (wire (a j))) :
    Answers n w S (code h e ports) (n + (u * slots h + t))
      (slot wire h (rename a e) (n + u * slots h) t) := by
  have hd := slots_pos h
  refine Answers.high (extra := false) (i := u * slots h + t) (by omega) hu ?_
  refine Answers.route hd false (by omega) hs ?_
  obtain ⟨eq, er⟩ := lane_unpack u ht
  simp only [Division.result, Bool.false_eq_true, ite_false, eq, er]
  rw [← relocate]
  exact emit_answers hd hs hp _

/-- A stage has `n` columns. Port specifications are used only in the
    proof of addressing. The code above has no access to `a` or `k`. -/
def layout (n h : Nat) (e : Expr) (a : Nat → Bus) : Layers where
  inputs := n
  width := n
  height := h
  body t i := rename (a (t*n+i)) e

theorem layout_valid {e : Expr} {a : Nat → Bus} (he : e.depth ≤ h)
    (ha : ∀ t i, i < n → ∀ j, a (t*n+i) j < n+t*n) (k : Nat) :
    (layout n h e a).Valid k := by
  intro t _ i hi
  exact ⟨rename_refs (ha t i hi) e, Nat.le_trans (Nat.le_of_eq (rename_depth _ _)) he⟩

theorem realizes {k : Nat} {e : Expr} {a : Nat → Bus}
    (ok : (layout n h e a).Valid k)
    (hw : ((layout n h e a).dag k).size ≤ 2^w) (hs : w + slots h ≤ S)
    (hp : ∀ u, u < k*n → ∀ j, Sends n w S (ports j) u
      ((layout n h e a).wire n id (a u j))) :
    (code h e ports).compile.Realizes (parameter n) ((layout n h e a).dag k) w S := by
  apply ((layout n h e a).realizes_iff ok _ _ _ _).mpr
  constructor
  · intro i hi q
    have hn : n ≤ 2^w := Nat.le_trans (Nat.le_add_right _ _) hw
    exact (input_answers e hi (Nat.lt_of_lt_of_le hi hn) hs q).compile
  intro t ht i hi j hj q
  let L := layout n h e a
  have eq : L.base t i = n + (t*n+i)*slots h := by
    change n + t * (n * slots h) + i * slots h = _
    rw [Nat.add_mul, Nat.mul_assoc t, Nat.add_assoc]
  have hit : L.base t i+j < 2^w := Nat.lt_of_lt_of_le (L.base_lt ht hi hj) hw
  rw [eq, Nat.add_assoc] at hit
  have ans := (patch_answers (h := h) (a (t*n+i)) (L.wire n id) e hj hit hs
    (hp _ (lane_bound ht hi)) q).compile
  rw [← Nat.add_assoc, ← eq] at ans
  exact ans

#print axioms localAddr_sends
#print axioms patch_answers
#print axioms realizes

end CCV.Generator.Template
