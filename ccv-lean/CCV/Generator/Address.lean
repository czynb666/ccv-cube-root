import CCV.Generator.Compile
import CCV.Generator.Division
import CCV.Generator.ParamArith
import CCV.Generator.ParamCompare
import CCV.Replay.Uniform

namespace CCV.Generator.Address

open CCV.Replay

/-- Interface at the start of an address routine. Commands must return both
    the read head and the scratch stack to their initial positions. -/
def Sends (n w S : Nat) (c : Cmd) (i j : Nat) : Prop :=
  ∀ q, Exec (parameter n) q S c ⟨parameter n, word w i, []⟩ ⟨parameter n, word w j, []⟩

def Answers (n w S : Nat) (a : Prog) (i : Nat) (g : Gate) : Prop :=
  ∀ q, Done (parameter n) q S a ⟨parameter n, word w i, []⟩ g.tag (g.out w q)

variable {n w S i j k d : Nat} {c e : Cmd} {a b : Prog} {g : Gate}

theorem Sends.seq (h : Sends n w S c i j) (h' : Sends n w S e j k) :
    Sends n w S (.seq c e) i k := fun q => .seq (h q) (h' q)

theorem Sends.skip (hs : w ≤ S) : Sends n w S .skip i i :=
  fun _ => .skip (by simpa [Store.cost])

theorem Sends.add (hs : w ≤ S) (extra : Bool) :
    Sends n w S (Param.addC extra) i (i+n+extra.toNat) := by
  intro q
  have h := Param.exec_addC (p := parameter n) (d := parameter n) (q := q) w i extra
  rw [parameter_value] at h
  exact h.mono hs

theorem Sends.sub (hs : w ≤ S) (extra : Bool) :
    Sends n w S (Param.subB false extra) (n+extra.toNat+i) i := by
  intro q
  have h := Param.exec_subB (p := parameter n) (d := parameter n) (q := q) w
    (n+extra.toNat+i) false extra (by simp [parameter_value])
  simp only [Bool.false_eq_true, ite_false, parameter_value, Nat.add_sub_cancel_left] at h
  exact h.mono hs

theorem Sends.load (hs : w ≤ S) : Sends n w S Param.load i n := by
  intro q
  have h := Param.exec_load (p := parameter n) (d := parameter n) (q := q) (word w i)
  rw [parameter_value, length_word] at h
  exact h.mono hs

theorem Sends.offset (hs : w ≤ S) (k : Nat) : Sends n w S (Unary.addConst k) i (i+k) :=
  fun _ => (Unary.exec_addConst w i k).mono hs

theorem Sends.back (hs : w ≤ S) (k : Nat) : Sends n w S (Unary.subConst k) (i+k) i :=
  fun _ => (Unary.exec_subConst w i k).mono hs

theorem Sends.divide (hd : 0 < d) (hi : i < 2^w) (hs : w + d ≤ S) :
    Sends n w S (Division.divide d) i (i/d) := fun _ => Division.divide_exec hd hi hs

theorem Answers.pre (h : Sends n w S c i j) (hk : Answers n w S a j g) :
    Answers n w S (.pre c a) i g := fun q => .pre (h q) (hk q)

theorem Answers.realizes {D : Dag} (h : ∀ i, i < D.size → Answers n w S a i (D.gate i)) :
    a.compile.Realizes (parameter n) D w S := Prog.realizes h

theorem Answers.input (hs : w ≤ S) : Answers n w S (.ret .inp) i (.inp i) :=
  fun _ => .ret (by simpa [Gate.out])

def drain : Cmd := .loop (fun v => v.main.isSome) (.act (fun _ => ⟨.stay, .pop, .keep⟩))

theorem drain_exec {p : List Bool} {q : Option Bool} (a : List Bool) (hs : a.length ≤ S) :
    Exec p q S drain ⟨p, a, []⟩ ⟨p, [], []⟩ := by
  induction a with
  | nil => exact .stop rfl hs
  | cons _ a ih =>
    have tail := ih (Nat.le_of_succ_le hs)
    exact .more rfl (.act hs tail.start_le) tail

def literal (x : Bool) : Prog := .pre drain (.ret (.lit x))

theorem Answers.literal (hs : w ≤ S) (x : Bool) : Answers n w S (literal x) i (.lit x) :=
  fun _ => .pre (drain_exec _ (by simpa)) (.ret (Nat.zero_le _))

def binary (op : Op) (left right : Cmd) : Prog :=
  .pre (.branch (fun v => v.q.isSome)
    (.branch (fun v => v.q.getD false) right left) drain) (.ret (.bin op))

theorem Answers.binary (op : Op) (hl : Sends n w S c i j) (hr : Sends n w S e i k) :
    Answers n w S (binary op c e) i (.bin op j k) := by
  have hs : w ≤ S := by simpa [Store.cost] using (hl none).start_le
  rintro (_ | (_ | _))
  · exact .pre (.no rfl (drain_exec _ (by simpa))) (.ret (Nat.zero_le _))
  · exact .pre (.yes rfl (.no rfl (hl _))) (.ret (by simpa [Gate.out]))
  · exact .pre (.yes rfl (.yes rfl (hr _))) (.ret (by simpa [Gate.out]))

def cmp (extra : Bool) := if extra then Param.Rel.le else Param.Rel.lt

/-- Dispatch on `i < n + extra`, subtract that length on the high arm. -/
def segment (extra : Bool) (lo hi : Prog) : Prog :=
  (cmp extra).dispatch fun low => if low then lo else .pre (Param.subB false extra) hi

private theorem cmp_eq (extra : Bool) (hi : i < 2^w) :
    (cmp extra).eval (num (word w i)) (num (parameter n)) = decide (i < n+extra.toNat) := by
  rw [num_word hi, parameter_value]
  cases extra <;> simp [cmp, Param.Rel.eval, Nat.lt_succ_iff]

theorem Answers.low {extra : Bool} (hs : w+1 ≤ S) (hi : i < 2^w) (h : i < n+extra.toNat)
    (hk : Answers n w S a i g) : Answers n w S (segment extra a b) i g := by
  intro q
  apply Param.Rel.dispatch_done _ _ (by simpa)
  rw [cmp_eq extra hi, decide_eq_true h]
  exact hk q

theorem Answers.high {extra : Bool} (hs : w+1 ≤ S) (hi : n+extra.toNat+i < 2^w)
    (hk : Answers n w S b i g) : Answers n w S (segment extra a b) (n+extra.toNat+i) g := by
  intro q
  apply Param.Rel.dispatch_done _ _ (by simpa)
  rw [cmp_eq extra hi, decide_eq_false (by omega)]
  exact .pre (Sends.sub (Nat.le_of_succ_le hs) extra q) (hk q)

theorem Answers.route {f : Nat → Prog} (hd : 0 < d) (keep : Bool)
    (hi : i < 2^w) (hs : w + d ≤ S)
    (hk : Answers n w S (f (i%d)) (Division.result d keep i) g) :
    Answers n w S (Division.route d keep f) i g :=
  fun q => Division.route_done hd keep hi hs (hk q)

#print axioms Answers.realizes
#print axioms Answers.binary
#print axioms Answers.high
#print axioms Answers.route

end CCV.Generator.Address
