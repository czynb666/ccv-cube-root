import CCV.NamedGraph.Checks
import CCV.IndexExpr.Main

namespace CCV.NamedGraph.Roots
open IndexExpr Replay Registers

variable {v : Nat}

def field (m w n : Expr v) := (m+w+n).log + 1
def depthSlots (m w n : Expr v) := ((m+w+n).top * 2).powC 17 * (2 : Expr v).powC 19 - 1
def inputCount (m w n : Expr v) := Rows.inputs (field m w n + 1) (w+n) m
def lengthCode (m w n : Expr v) := m + field m w n * (2+w+n+n)

private theorem slots_calc (a : Nat) : (2^a * 2)^17 * 2^19 - 1 = Sharing.slots (17*(a+1)+18) := by
  rw [Sharing.slots, ← Nat.pow_succ 2 a, ← Nat.pow_mul, ← Nat.pow_add, Nat.mul_comm (a+1)]

theorem eval_slots (m w n : Expr v) (z : Nat) (x : Bank v) :
    (depthSlots m w n).eval z x = Sharing.slots (height (m.eval z x) (w.eval z x) (n.eval z x)) := by
  let a := (m.eval z x + w.eval z x + n.eval z x).log2
  change (((m+w+n).top * 2).powC 17).eval z x * ((2 : Expr v).powC 19).eval z x - 1 = _
  have hb : ((m+w+n).top * 2).eval z x = 2^a * 2 := rfl
  rw [Expr.eval_powC, Expr.eval_powC, hb, show (2 : Expr v).eval z x = 2 from rfl, slots_calc]
  rfl

def flagCode (m w n : Expr v) :=
  let u := depthSlots m w n
  lengthCode m w n + inputCount m w n * u + (u-1)

theorem eval_flag (m w n : Expr v) (z : Nat) (x : Bank v) :
    (flagCode m w n).eval z x = ok (m.eval z x) (w.eval z x) (n.eval z x) := by
  change (lengthCode m w n).eval z x + (inputCount m w n).eval z x * (depthSlots m w n).eval z x +
    ((depthSlots m w n).eval z x - 1) = _
  rw [eval_slots]
  rfl

def frontCode (m w n : Expr v) :=
  lengthCode m w n + (inputCount m w n + 1 + 2*(w+n))*depthSlots m w n

theorem eval_front (m w n : Expr v) (z : Nat) (x : Bank v) (s : Nat) :
    (frontCode m w n).eval z x = (front (m.eval z x) (w.eval z x) (n.eval z x) s).size := by
  change (lengthCode m w n).eval z x + (inputCount m w n + 1 + 2*(w+n)).eval z x *
    (depthSlots m w n).eval z x = _
  rw [eval_slots, front, Encoding.Circuit.dag_size, bus, List.length_ofFn]
  rfl

def endCode (q : Expr v) := q + q + (q.top * 8 - 1 - 1)

theorem eval_end (q : Expr v) (z : Nat) (x : Bank v) :
    (endCode q).eval z x = lastPin (q.eval z x) := by
  let a := q.eval z x
  change a+a+(2^a.log2*8-1-1) = a+a+0*Sharing.slots (a.log2+2)+(Sharing.slots (a.log2+2)-1)
  rw [Nat.zero_mul, Nat.add_zero, Sharing.slots, Nat.add_assoc a.log2, Nat.pow_add]

def valueCode (m w n s : Expr v) := frontCode m w n + graphSize (field m w n + 1) (w+n) m s +
  endCode (2*(w+n))

theorem eval_value (m w n s : Expr v) (z : Nat) (x : Bank v) :
    (valueCode m w n s).eval z x = rawPin (m.eval z x) (w.eval z x) (n.eval z x) (s.eval z x) := by
  change (frontCode m w n).eval z x + (graphSize (field m w n + 1) (w+n) m s).eval z x +
    (endCode (2*(w+n))).eval z x = _
  rw [eval_front m w n z x (s.eval z x), eval_graphSize, eval_end]
  rfl

def address (m w n s : Nat) (target : Bool) := if target then rawPin m w n s else ok m w n

private theorem clip (m w n s : Nat) : rawPin m w n (min (rows w n) s) = rawPin m w n s := by
  have e (a : Nat) : (front m w n a).size = tape m w n + lanes m w n * Sharing.slots (height m w n) := by
    rw [front, Encoding.Circuit.dag_size, bus, List.length_ofFn]
  simp only [rawPin, body, splice_size, e, core, (SeriesDag.Encoded.graph_size _ _ _ _).2,
    (RowLayout.size_exact _ _ _ _).2, Nat.min_eq_right (Nat.min_le_left (rows w n) s)]

def request (m w n s : Nat) (target : Bool) :=
  let b := tape m w n + 2
  (((m*b+w)*b+n)*b+min (rows w n) s)*2+target.toNat

private theorem digits (m w n s : Nat) :
    let b := tape m w n + 2
    m < b ∧ w < b ∧ n < b ∧ min (rows w n) s < b := by
  have hr := Nat.le_mul_of_pos_left (2+w+n+n) (show 0 < Encoding.Extra.Named.size m w n from Nat.succ_pos _)
  unfold tape rows
  omega

theorem request_lt (m w n s : Nat) (target : Bool) : request m w n s target < (tape m w n + 2)^5 := by
  let b := tape m w n + 2
  have lane {j a t : Nat} (h : a < b^j) (ht : t < b) : a*b+t < b^(j+1) := by
    rw [Nat.pow_succ]
    have hh := Nat.mul_le_mul_right b h
    rw [Nat.succ_mul] at hh
    omega
  obtain ⟨hm,hw,hn,hc⟩ := digits m w n s
  have h := lane (lane (lane (show m < b^1 by rw [Nat.pow_one]; exact hm) hw) hn) hc
  have hg := Nat.mul_le_mul_left (b^4) (show 2 ≤ b by unfold b; omega)
  change ((m*b+w)*b+n)*b+min (rows w n) s < b^4 at h
  change (((m*b+w)*b+n)*b+min (rows w n) s)*2+target.toNat < b^5
  rw [Nat.pow_succ]
  have ht : target.toNat < 2 := by cases target <;> decide
  omega

def choose (m w n s t : Expr v) : Expr v := .iteLt t 1 (flagCode m w n) (valueCode m w n s)

def selector : Expr 1 :=
  let b := Expr.param + 2
  let a := Expr.idNo / 2
  choose (a/b/b/b) (a/b/b%b) (a/b%b) (a%b) (Expr.idNo%2)

theorem selector_eq (m w n s : Nat) (target : Bool) :
    selector.eval (tape m w n) (arg (request m w n s target)) = address m w n s target := by
  have step (m w n s t : Expr 1) (z : Nat) (x : Bank 1) :
      (choose m w n s t).eval z x = if t.eval z x < 1 then ok (m.eval z x) (w.eval z x) (n.eval z x)
      else rawPin (m.eval z x) (w.eval z x) (n.eval z x) (s.eval z x) := by
    rw [choose, Expr.eval, eval_flag, eval_value]
    rfl
  rw [selector, step]
  let b := tape m w n+2
  let i := request m w n s target
  let a := ((m*b+w)*b+n)*b+min (rows w n) s
  change (if i%2 < 1 then ok (i/2/b/b/b) (i/2/b/b%b) (i/2/b%b)
    else rawPin (i/2/b/b/b) (i/2/b/b%b) (i/2/b%b) (i/2%b)) = _
  obtain ⟨_,hw,hn,hc⟩ := digits m w n s
  obtain ⟨h1,t1⟩ := Sharing.lane_unpack a (show target.toNat < 2 by cases target <;> decide)
  obtain ⟨h2,t2⟩ := Sharing.lane_unpack ((m*b+w)*b+n) hc
  obtain ⟨h3,t3⟩ := Sharing.lane_unpack (m*b+w) hn
  obtain ⟨h4,t4⟩ := Sharing.lane_unpack m hw
  change i/2 = a at h1
  change i%2 = target.toNat at t1
  change a/b = _ at h2
  change a%b = _ at t2
  rw [h1,t1,h2,t2,h3,t3,h4,t4,clip]
  cases target <;> rfl

theorem machine (m w n s : Nat) (target : Bool) :
    selector.Returns 5 (tape m w n) (request m w n s target) (address m w n s target) :=
  (selector_eq m w n s target) ▸ selector.returns 5 (request_lt m w n s target)

theorem fits (m w n s : Nat) (target : Bool) :
    let W := selector.pin.width 5 (tape m w n)
    request m w n s target < 2^W ∧ address m w n s target < 2^W := by
  let k := selector.pin.exponent 5
  let L := tape m w n
  have hr : 5 ≤ k := Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)
  have he : selector.degree 5 ≤ k := Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..)
  have hi := request_lt m w n s target
  have hu := (selector.small_of_bound 5 L (arg (request m w n s target)) (fun _ => hi)
    (Expr.fit_degree L he)).lt
  rw [selector_eq] at hu
  exact ⟨Nat.lt_of_lt_of_le hi (Expr.fit_degree L hr),hu⟩

/-- Replay uses the unrolled graph's original root, not the last-layer copy.
    The two physical addresses need not agree, but their values always do. -/
theorem visible (m w n s : Nat) (target : Bool) :
    let C := raw m w n s
    let j := address m w n s target
    j < C.size ∧ C.depth j ≤ limit m w n s ∧ ∀ xs,
      C.eval xs j = (net m w n s).eval xs (if target then result m w n s else flag m w n s) := by
  intro C j
  let b : Encoding.Extra.Named.Data m w n := ⟨fun _ => false⟩
  have h : j < C.size ∧ C.depth j ≤ limit m w n s := by
    cases target with
    | true => exact ⟨(raw_spec b s).1, (raw_spec b s).2.1⟩
    | false =>
      obtain ⟨hi,hd,_⟩ := body_ok b s
      change ok m w n < (raw m w n s).size ∧ (raw m w n s).depth (ok m w n) ≤ _
      rw [raw, splice_size, old_depth _ _ hi, limit]
      omega
  refine ⟨h.1,h.2,fun xs => ?_⟩
  have he := ((BooleanGraph.pin_spec C h.1 h.2).2 xs).symm
  cases target <;> exact he

theorem output_machine (m w n s : Nat) (target : Bool) :
    let L := tape m w n
    let W := selector.pin.width 5 L
    let M := selector.pin.gen
    let i := request m w n s target
    let j := address m w n s target
    let init := M.start (parameter L) none (word W i)
    let done := M.stop .inp (word W j)
    i < 2^W ∧ j < 2^W ∧ j < (raw m w n s).size ∧
      (raw m w n s).depth j ≤ 4097 * Capacity.blocks s * (factor * sizeBits L^3) ∧
      Run M.step M.cost (selector.pin.budget 5 L) init done ∧
      ∃ t, Run.iter M.step init t = some done ∧ Run.peak M.step M.cost init t = selector.pin.regs*W+1 := by
  intro L W M i j init done
  have h := visible m w n s target
  have fit := fits m w n s target
  refine ⟨fit.1,fit.2,h.1,Nat.le_trans h.2.1 (latency m w n s),machine m w n s target,?_⟩
  have hp := selector.pin.exact_peak 5 (request_lt m w n s target) none
  change (∃ t, Run.iter M.step init t = some (M.stop .inp (word W (selector.eval L (arg i)))) ∧
      Run.peak M.step M.cost init t = selector.pin.regs*W+1) at hp
  have he : selector.eval L (arg i) = j := selector_eq m w n s target
  rwa [he] at hp

#print axioms eval_value
#print axioms request_lt
#print axioms selector_eq
#print axioms machine
#print axioms fits
#print axioms visible
#print axioms output_machine

end CCV.NamedGraph.Roots
