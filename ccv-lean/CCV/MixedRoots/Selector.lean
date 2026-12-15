import CCV.MixedRoots.Layout
import CCV.MixedRoots.Request
import CCV.IndexExpr.Generator

namespace CCV.MixedRoots
open IndexExpr Registers

variable {P k N v : Nat}

def column (x t : Nat) : Nat := if t < 2 then x else if x < 1 then 0 else x+2

theorem column_kind (t : Option Model.Kind) : column (kindNo t) 1 = Out.kindCol t := by
  rcases t with _ | (_ | _) <;> rfl

theorem column_value (x : Option (Model.Val N)) : column (valueNo x) 2 = Out.valueCol x := by
  rcases x with _ | ((_ | _) | (_ | j | _)) <;> rfl

/-- Except for the flag, every answer has the same prefix. For the size
    query the suffix counts the whole terminal fragment, not a gate ID. -/
def response (m P k i x t : Nat) :=
  if t < 1 then MixedInput.flag m P (k+1) else
    origin m P k + if t < 3 then Out.addr P (k+1) 0 i (column x t) else MixedOut.totalN P (k+1)

private theorem relocate (P N a i c : Nat) : a + Out.addr P N 0 i c = Out.addr P N a i c := by
  simp only [Out.addr, Sharing.root, Nat.add_assoc, Nat.zero_add]

theorem response_eq (hn : 3 ≤ k+1) (m : Nat) (q : Request P (k+1)) :
    response m P k q.row q.symbol q.tag = q.answer hn m := by
  rcases q with (_ | ⟨i,t⟩ | ⟨i,x⟩) | _
  · exact (flag_eq hn m P).symm
  · change origin m P k + Out.addr P (k+1) 0 i (column (kindNo t) 1) =
      ((MixedGraph.outputs hn m P).row i).kind t
    rw [column_kind, relocate, kind_eq]
  · change origin m P k + Out.addr P (k+1) 0 i (column (valueNo x) 2) =
      ((MixedGraph.outputs hn m P).row i).value x
    rw [column_value, relocate, value_eq]
  · exact (graph_extent hn m P).symm

private def branch (a b u w : Form v) : Form v :=
  ⟨.iteLt a.term b.term u.term w.term, fun z s => if a.val z s < b.val z s then u.val z s else w.val z s,
    by intro z s; rw [Expr.eval, a.spec, b.spec, u.spec, w.spec]⟩

def select (m P k i x t : Form v) : Form v :=
  let c := branch t 2 x (branch x 1 0 (x+2))
  let suffix := branch t 3 (Out.cell P (k+1) 0 i c) (Out.total P (k+1))
  Form.named (fun z s => response (m.val z s) (P.val z s) (k.val z s) (i.val z s) (x.val z s) (t.val z s))
    (branch t 1 (Front.flag m P (k+1)) (Layout.startOut m P k + suffix))

def decode (b i : Expr v) : Expr v :=
  let a := i / 4
  (select (.ofExpr (a/b/b/b/b)) (.ofExpr (a/b/b/b%b)) (.ofExpr (a/b/b%b))
    (.ofExpr (a/b%b)) (.ofExpr (a%b)) (.ofExpr (i%4))).term

theorem eval_decode (b i : Expr v) (z : Nat) (s : Bank v) :
    (decode b i).eval z s =
      let B := b.eval z s
      let I := i.eval z s
      let a := I / 4
      response (a/B/B/B/B) (a/B/B/B%B) (a/B/B%B) (a/B%B) (a%B) (I%4) := by
  unfold decode
  rw [Form.spec]
  rfl

def selector : Expr 1 := decode (.param + 2) .idNo

theorem eval_word (L i : Nat) :
    selector.eval L (arg i) =
      let b := L + 2
      let a := i / 4
      response (a/b/b/b/b) (a/b/b/b%b) (a/b/b%b) (a/b%b) (a%b) (i%4) := by
  rw [selector, eval_decode]
  rfl

theorem eval_selector (hn : 3 ≤ k+1) (m : Nat) (q : Request P (k+1)) :
    selector.eval (scale m P (k+1)) (arg (q.code m)) = q.answer hn m := by
  rw [eval_word]
  exact (q.unpack m response).trans (response_eq hn m q)

theorem eval_output (hn : 3 ≤ k+1) (m : Nat) (q : Root P (k+1)) :
    selector.eval (scale m P (k+1)) (arg ((Request.output q).code m)) =
      q.locate (MixedGraph.outputs hn m P) :=
  eval_selector hn m (.output q)

theorem eval_size (hn : 3 ≤ k+1) (m P : Nat) :
    selector.eval (scale m P (k+1)) (arg ((Request.size (P := P) (N := k+1)).code m)) =
      (MixedGraph.graph hn m P).size :=
  eval_selector hn m (.size (P := P))

#print axioms response_eq
#print axioms eval_decode
#print axioms eval_selector
#print axioms eval_output
#print axioms eval_size

end CCV.MixedRoots
