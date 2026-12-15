import CCV.NamedGraph.Semantic
import CCV.NamedGraph.Splice

namespace CCV.NamedGraph

open Encoding hiding accept depth_accept eval_accept
open Encoding.Extra Encoding.Extra.Named Words Replay

def dataLen (m w n : Nat) := length m w n + m
def channels (w n : Nat) := 2 * rows w n
def lanes (m w n : Nat) := dataLen m w n + 1 + channels w n

def signal (m w n s i : Nat) : Expr :=
  if i < length m w n then description m w n i
  else if i < dataLen m w n then .var (i - length m w n)
  else if i = dataLen m w n then accept m w n s
  else eqWordConst (bits m w n) (i - (dataLen m w n + 1)) (query m w n)

def bus (m w n s : Nat) := List.ofFn fun i : Fin (lanes m w n) => signal m w n s i.val
def front (m w n s : Nat) := Circuit.dag (tape m w n) (height m w n) (bus m w n s)
def pin (m w n : Nat) := Circuit.address (tape m w n) (height m w n)
def body (m w n s : Nat) := splice (front m w n s) (core m w n s) (pin m w n)
def ok (m w n : Nat) := pin m w n (dataLen m w n)
def mask (m w n p : Nat) := pin m w n (dataLen m w n + 1 + p)
def value (m w n s p : Nat) := (front m w n s).size + port m w n s p
def bodyD (m w n s : Nat) := height m w n + 1 + 1 + cost m w n s

variable {m w n s i : Nat} {b : Data m w n} {d : Task m w n}

theorem signal_depth (m w n s i : Nat) : (signal m w n s i).depth ≤ height m w n := by
  unfold signal
  split
  · exact description_depth _ _ _ _
  split
  · exact Nat.zero_le _
  split
  · unfold height
    have := depth_accept m w n s
    omega
  · have hh : bits m w n ≤ 2^(bits m w n) := Nat.le_of_lt Nat.lt_two_pow_self
    have hd := depth_eqWordConst_of_le (i-(dataLen m w n+1)) hh (route_depth m w n s).2.1
    unfold height
    unfold bits at hd
    exact Nat.le_trans hd (by omega)

theorem front_spec (b : Data m w n) (s : Nat) (hi : i < lanes m w n) :
    let a := front m w n s
    let q := pin m w n i
    q < a.size ∧ a.depth q ≤ height m w n + 1 ∧
      a.eval (List.ofFn b.bits) q = (signal m w n s i).eval b.env := by
  have hh (e : Expr) (he : e ∈ bus m w n s) : e.depth ≤ height m w n := by
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp he
    exact signal_depth _ _ _ _ _
  have hi' : (bus m w n s)[i]? = some (signal m w n s i) := by simp [bus, hi]
  have hx : (List.ofFn b.bits).length ≤ tape m w n := Nat.le_of_eq List.length_ofFn
  have h := Circuit.output_spec hh hi' hx
  rw [named_env] at h
  exact h

theorem gate_data (b : Data m w n) (s : Nat) (hi : i < dataLen m w n) :
    (signal m w n s i).eval b.env = (desc b ++ ext b)[i]?.getD false := by
  have hl : (desc b).length = length m w n := List.length_ofFn
  rw [signal]
  split
  next h =>
    rw [List.getElem?_append_left (by omega)]
    simp [desc,h]
  next h =>
    rw [List.getElem?_append_right (by omega), hl, Expr.eval]
    change _ = codeInput (ext b) _
    rw [ext_input, Tape.input, ite_eq_left (by unfold dataLen at hi; omega)]

theorem body_ok (b : Data m w n) (s : Nat) :
    let a := body m w n s
    let p := ok m w n
    p < a.size ∧ a.depth p ≤ bodyD m w n s ∧
      (a.eval (List.ofFn b.bits) p = true ↔ ∃ d, decode s b = some d) := by
  have hi := front_spec b s (i := dataLen m w n) (by unfold lanes; omega)
  have he : signal m w n s (dataLen m w n) = accept m w n s := by
    simp [signal, dataLen, Nat.not_lt.mpr (Nat.le_add_right _ _)]
  unfold body ok bodyD
  refine ⟨Nat.lt_of_lt_of_le hi.1 (Nat.le_add_right _ _),?_,?_⟩
  · rw [old_depth _ _ hi.1]
    exact Nat.le_trans hi.2.1 (by omega)
  · rw [old_eval _ _ _ hi.1, hi.2.2, he, eval_accept]

theorem body_mask (h : Reads b d) (s : Nat) (hi : i < channels w n) :
    let a := body m w n s
    let p := mask m w n i
    p < a.size ∧ a.depth p ≤ bodyD m w n s ∧
      (a.eval (List.ofFn b.bits) p = true ↔ d.loc d.time.val d.wire = i) := by
  have hp := front_spec b s (i := dataLen m w n + 1 + i) (by unfold lanes; omega)
  have he : signal m w n s (dataLen m w n + 1 + i) = eqWordConst (bits m w n) i (query m w n) := by
    rw [signal, ite_eq_right (by unfold dataLen; omega), ite_eq_right (by omega),
      ite_eq_right (by omega), Nat.add_sub_cancel_left]
  unfold body mask bodyD
  refine ⟨Nat.lt_of_lt_of_le hp.1 (Nat.le_add_right _ _),?_,?_⟩
  · rw [old_depth _ _ hp.1]
    exact Nat.le_trans hp.2.1 (by omega)
  · rw [old_eval _ _ _ hp.1, hp.2.2, he, eval_eqWordConst, bits, val_query h]

theorem body_value (b : Data m w n) (s : Nat) (hi : i < channels w n) :
    let a := body m w n s
    let p := value m w n s i
    p < a.size ∧ a.depth p ≤ bodyD m w n s ∧
      a.eval (List.ofFn b.bits) p = (core m w n s).eval (desc b ++ ext b) (port m w n s i) := by
  have hp := port_bound m w n s i hi
  have hh : (core m w n s).inputs = dataLen m w n :=
    (SeriesDag.Encoded.graph_size (bits m w n) (rows w n) m s).1
  have hs := splice_spec (a := front m w n s) (b := core m w n s) (pins := pin m w n)
    (k := height m w n + 1) (List.ofFn b.bits) (desc b ++ ext b) (by
      intro j hj
      rw [hh] at hj
      have u := front_spec b s (i := j) (by unfold lanes; omega)
      exact ⟨u.1, u.2.1, u.2.2.trans (gate_data b s hj)⟩) hp.1
  exact ⟨Nat.add_lt_add_left hp.1 _, Nat.le_trans hs.1 (Nat.add_le_add_left hp.2 _), hs.2⟩

#print axioms front_spec
#print axioms body_ok
#print axioms body_mask
#print axioms body_value

end CCV.NamedGraph
