import CCV.Lift.MixedOrder
import CCV.Model.Checking

namespace CCV.Lift.Mixed

open CCV.Model

variable {N : Nat} {V : Type} (A : Ops N V)

def Ops.bounded (a : V) := A.inv (A.add A.I (A.inv a))
def Ops.tol := A.inv (A.num 8)
def Ops.cutoff := A.inv (A.num 4)

def Band (z a : V) : Prop := A.le z (A.add a A.tol) ∧ A.le a (A.add z A.tol)

/-- The numerical analysis only needs to control each signature coordinate
of the bounded readout. No discrete answer is assumed. -/
def Close (u : Val N) (m : V) : Prop :=
  match u with
  | .bit _ => Band A m (A.proj u)
  | .plane _ => ∀ i, Band A (A.ellP i m) (A.ellP i (A.proj u)) ∧
      Band A (A.ellQ i m) (A.ellQ i (A.proj u))

structure Angles : Prop where
  zero : A.le (A.add (A.num 0) A.tol) A.cutoff
  one : ¬ A.le A.I (A.add A.cutoff A.tol)
  sigma : ¬ A.le A.sigma (A.add A.cutoff A.tol)
  botP : ∀ i, A.ellP i (A.num 0) = A.num 0
  botQ : ∀ i, A.ellQ i (A.num 0) = A.num 0
  topQ : ∀ i, A.ellQ i A.I = A.I
  sameP : ∀ i, A.ellP i (A.P i) = A.I
  sameQ : ∀ i, A.ellQ i (A.P i) = A.num 0
  diffQ : ∀ i j, i ≠ j → A.ellQ i (A.P j) = A.sigma

variable [DecidableRel A.le]

/-- A small Q-coordinate singles out the matching atom, except that all
Q-coordinates vanish at bottom. The P-coordinate distinguishes those cases. -/
def inspect (m : V) : List (Fin N) → Plane N
  | [] => .top
  | i :: is =>
    if A.le (A.ellQ i m) A.cutoff then
      if A.le (A.ellP i m) A.cutoff then .bot else .atom i
    else inspect m is

def decode (k : Kind) (y : V) : Val N :=
  match k with
  | .bit => .bit (if A.le (A.bounded y) A.cutoff then false else true)
  | .plane => .plane (inspect A (A.bounded y) (List.finRange N))

variable {A} {R : V}

theorem decode_correct (h : OrderLaws A R) (ang : Angles A) (hn : 0 < N)
    {u : Val N} {y : V} (close : Close A u (A.bounded y)) : decode A u.kind y = u := by
  have small {z : V} (hz : Band A z (A.num 0)) : A.le z A.cutoff :=
    h.trans hz.1 ang.zero
  have large {z a : V} (ha : ¬ A.le a (A.add A.cutoff A.tol)) (hz : Band A z a) :
      ¬ A.le z A.cutoff := fun he => ha (h.trans hz.2 (h.add_mono he (h.refl _)))
  cases u with
  | bit b =>
    cases b with
    | false => simp [Val.kind, decode, small close]
    | true => simp [Val.kind, decode, large ang.one close]
  | plane u =>
    simp only [Val.kind, decode, Val.plane.injEq]
    cases u with
    | bot =>
      have ne := List.mem_finRange (⟨0, hn⟩ : Fin N)
      cases he : List.finRange N with
      | nil => simp [he] at ne
      | cons i is =>
        obtain ⟨p, q⟩ := close i
        simp only [Ops.proj, ang.botP, ang.botQ] at p q
        rw [inspect, ite_eq_left (small q), ite_eq_left (small p)]
    | top =>
      induction List.finRange N with
      | nil => rfl
      | cons i is ih =>
        have q := (close i).2
        rw [Ops.proj, ang.topQ] at q
        rw [inspect, ite_eq_right (large ang.one q), ih]
    | atom j =>
      suffices ∀ is : List (Fin N), j ∈ is → inspect A (A.bounded y) is = .atom j from
        this _ (List.mem_finRange j)
      intro is
      induction is with
      | nil => simp
      | cons i is ih =>
        intro hj
        obtain ⟨p, q⟩ := close i
        rw [Ops.proj] at p q
        by_cases hij : i = j
        · subst i
          rw [ang.sameP] at p
          rw [ang.sameQ] at q
          rw [inspect, ite_eq_left (small q), ite_eq_right (large ang.one p)]
        · rw [ang.diffQ i j hij] at q
          rw [inspect, ite_eq_right (large ang.sigma q)]
          exact ih ((List.mem_cons.mp hj).resolve_left (Ne.symm hij))

theorem static_kinds {x} {gs : List (Gate N)} {s} (h : run x gs = some s) (p : Nat) :
    (kindsOf gs).out p = (s.out p).map Val.kind := by
  have e : check gs = some s.kinds := by rw [check_eq_map_run x, h]; rfl
  rw [((check_some_iff gs _).mp e).2]
  rfl

#print axioms decode_correct
#print axioms static_kinds

end CCV.Lift.Mixed
