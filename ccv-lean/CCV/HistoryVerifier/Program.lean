import CCV.HistoryVerifier.Usage

namespace CCV.HistoryVerifier
open Replay

/-- Fixed registers, including banks of them. The encoding, not the value
    of a natural number stored in a register, determines its bit charge. -/
class Reg (A : Type) where
  bits : Nat
  enc : A → Fin bits → Bool
  inj : ∀ {a b}, enc a = enc b → a = b

def width (A : Type) [r : Reg A] := r.bits

instance : Reg Bool where
  bits := 1
  enc a _ := a
  inj h := congrFun h 0

instance (n : Nat) : Reg (Fin n) where
  bits := sizeBits n
  enc a i := (word (sizeBits n) a.val)[i.val]'(by simp)
  inj := by
    intro a b h
    have lt : n < 2^sizeBits n := Nat.lt_trans (by omega : n < n+2) Nat.lt_log2_self
    apply Fin.ext
    apply (word_inj (Nat.lt_trans a.isLt lt) (Nat.lt_trans b.isLt lt)).mp
    apply List.ext_getElem (by simp)
    intro i hi _
    exact congrFun h ⟨i, by simpa using hi⟩

variable {A B : Type}

instance [r : Reg A] : Reg (Option A) where
  bits := r.bits+1
  enc
    | none => fun _ => false
    | some a => Fin.cases true (fun i => r.enc a i)
  inj := by
    intro a b h
    have e := congrFun h 0
    cases a <;> cases b <;> simp at e ⊢
    apply r.inj
    funext i
    simpa using congrFun h i.succ

instance [r : Reg A] (n : Nat) : Reg (Fin n → A) where
  bits := n*r.bits
  enc a i := if h : i.val / r.bits < n then
    if k : i.val % r.bits < r.bits then r.enc (a ⟨_, h⟩) ⟨_, k⟩ else false
    else false
  inj := by
    intro a b h
    funext i
    apply r.inj
    funext j
    have hj := j.isLt
    have hp : 0 < r.bits := Nat.zero_lt_of_lt hj
    have hx := Nat.mul_le_mul_right r.bits i.isLt
    rw [Nat.succ_mul] at hx
    let k : Fin (n*r.bits) := ⟨j.val + i.val*r.bits, by omega⟩
    have d : k.val / r.bits = i.val := by
      simp [k, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hj]
    have m : k.val % r.bits = j.val := by simp [k, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
    simpa only [d, m, i.isLt, j.isLt, dite_true] using congrFun h k

instance [r : Reg A] [s : Reg B] : Reg (A × B) where
  bits := r.bits+s.bits
  enc a i := if h : i.val < r.bits then r.enc a.1 ⟨_, h⟩ else
    s.enc a.2 ⟨i.val-r.bits, by omega⟩
  inj := by
    intro a b h
    apply Prod.ext
    · apply r.inj
      funext i
      simpa only [i.isLt, dite_true] using congrFun h ⟨i.val, by omega⟩
    · apply s.inj
      funext i
      have hn : ¬ r.bits + i.val < r.bits := by omega
      simpa only [hn, dite_false, Nat.add_sub_cancel_left] using congrFun h ⟨r.bits+i.val, by omega⟩

/-- Registers on the outside, submachine steps on the inside. `read`
    is sampled only when `step` is undefined. There is no fuel field. -/
structure Prog (A : Type) where
  Cfg : Type
  start : Cfg
  step : Cfg → Option Cfg
  cost : Cfg → Nat
  read : Cfg → Option A
  usage : ∀ s, Usage (cost s)

namespace Prog

def Runs (p : Prog A) (b : Nat) (a : A) : Prop :=
  ∃ t, Run p.step p.cost b p.start t ∧ p.step t = none ∧ p.read t = some a

variable {p : Prog A} {a : A} {b c : Nat}

theorem Runs.mono (h : p.Runs b a) (e : b ≤ c) : p.Runs c a := by
  obtain ⟨t, r, hs, hr⟩ := h
  exact ⟨t, r.mono e, hs, hr⟩

theorem Runs.unique {a' : A} (h : p.Runs b a) (h' : p.Runs c a') : a = a' := by
  obtain ⟨t, r, ht, et⟩ := h
  obtain ⟨u, s, hu, eu⟩ := h'
  cases r.terminal_unique s ht hu
  exact Option.some.inj (et.symm.trans eu)

theorem Runs.measured (h : p.Runs b a) :
    ∃ n t, Run.iter p.step p.start n = some t ∧ p.step t = none ∧ p.read t = some a ∧
      Run.peak p.step p.cost p.start n ≤ b := by
  obtain ⟨t, r, ht, et⟩ := h
  obtain ⟨n, hn, hb⟩ := r.to_iter
  exact ⟨n, t, hn, ht, et, hb⟩

def ret [Reg A] (a : A) : Prog A :=
  ⟨A, a, fun _ => none, fun _ => width A, some, fun _ => .fixed _⟩

theorem ret_run [Reg A] (a : A) : (ret a).Runs (width A) a :=
  ⟨a, .refl (Nat.le_refl _), rfl, rfl⟩

/-- During a second call the first machine's configuration is gone. The
    saved result is an explicit component of the new configuration. -/
def bind [Reg A] (p : Prog A) (k : A → Prog B) : Prog B where
  Cfg := p.Cfg ⊕ (Σ a, (k a).Cfg)
  start := .inl p.start
  step
    | .inl x => match p.step x with
      | some y => some (.inl y)
      | none => (p.read x).map fun v => .inr ⟨v, (k v).start⟩
    | .inr ⟨v, x⟩ => ((k v).step x).map fun y => .inr ⟨v, y⟩
  cost
    | .inl x => p.cost x
    | .inr ⟨v, x⟩ => width A + (k v).cost x
  read
    | .inl _ => none
    | .inr ⟨v, x⟩ => (k v).read x
  usage
    | .inl x => p.usage x
    | .inr ⟨v, x⟩ => (Usage.fixed (width A)).merge ((k v).usage x)

theorem Runs.bind [Reg A] (h : p.Runs b a) {k : A → Prog B} {v : B} (hk : (k a).Runs c v) :
    (p.bind k).Runs (max b (width A + c)) v := by
  obtain ⟨s, r, hs, es⟩ := h
  obtain ⟨t, r', ht, et⟩ := hk
  let m := p.bind k
  let w := max b (width A + c)
  have l : Run m.step m.cost w m.start (.inl s) :=
    r.map Sum.inl (fun x y e => by simp [m, Prog.bind, e])
      (fun _ e => Nat.le_trans e (Nat.le_max_left ..))
  have u : Run m.step m.cost w (.inr ⟨a, (k a).start⟩) (.inr ⟨a, t⟩) :=
    r'.map (step' := m.step) (cost' := m.cost) (fun x => .inr ⟨a, x⟩) (fun x y e => by simp [m, Prog.bind, e])
      (fun _ e => Nat.le_trans (Nat.add_le_add_left e _) (Nat.le_max_right ..))
  exact ⟨_, l.trans (.cons (by simp [m, Prog.bind, hs, es]) l.end_le u),
    by simp [Prog.bind, ht], et⟩

#print axioms Runs.measured
#print axioms Runs.bind

end Prog
end CCV.HistoryVerifier
