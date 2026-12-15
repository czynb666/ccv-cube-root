import CCV.HistoryVerifier.Program

namespace CCV.HistoryVerifier.Prog
open Replay

variable {A : Type} [Reg A] {n b : Nat}

inductive Loop (f : Fin n → A → Prog A) where
  | wait (i : Fin (n+1)) (a : A)
  | call (i : Fin n) (a : A) (x : (f i a).Cfg)

/-- One bounded counter and one accumulator. Returning from the body
    discards the entire submachine before advancing to the next index. -/
def loop (a : A) (f : Fin n → A → Prog A) : Prog A where
  Cfg := Loop f
  start := .wait 0 a
  step
    | .wait i v => if h : i.val < n then
        some (.call ⟨_, h⟩ v (f ⟨_, h⟩ v).start) else none
    | .call i v x => match (f i v).step x with
      | some y => some (.call i v y)
      | none => ((f i v).read x).map (.wait i.succ)
  cost
    | .wait _ _ => sizeBits (n+1) + width A
    | .call i v x => sizeBits (n+1) + width A + (f i v).cost x
  read
    | .wait _ v => some v
    | .call .. => none
  usage
    | .wait _ _ => .fixed _
    | .call i v x => (Usage.fixed (sizeBits (n+1) + width A)).merge ((f i v).usage x)

theorem loop_run {a : A} {f : Fin n → A → Prog A} (x : Nat → A) (hx : x 0 = a)
    (h : ∀ i : Fin n, (f i (x i.val)).Runs b (x (i.val+1))) :
    (loop a f).Runs (sizeBits (n+1) + width A + b) (x n) := by
  let p := loop a f
  let w := sizeBits (n+1) + width A + b
  have start (k : Nat) (hk : k ≤ n) :
      Run p.step p.cost w p.start (.wait ⟨k, Nat.lt_succ_of_le hk⟩ (x k)) := by
    induction k with
    | zero => rw [hx]; exact .refl (Nat.le_add_right ..)
    | succ k ih =>
      let i : Fin n := ⟨k, hk⟩
      obtain ⟨s, r, he, hr⟩ := h i
      have sub : Run p.step p.cost w (.call i (x k) (f i (x k)).start) (.call i (x k) s) :=
        r.map (step' := p.step) (cost' := p.cost) (Loop.call i (x k))
          (fun _ _ e => by simp [p, loop, i] at e ⊢; rw [e])
          (fun _ l => Nat.add_le_add_left l _)
      have lt : k < n := hk
      refine (ih (by omega)).trans (.cons (by simp [p, loop, i, lt]) (Nat.le_add_right ..)
        (sub.trans (.single ?_ sub.end_le (Nat.le_add_right ..))))
      change (f i (x k)).step s = none at he
      change (f i (x k)).read s = some (x (k+1)) at hr
      simp [p, loop, he, hr]; rfl
  exact ⟨_, start n (Nat.le_refl _), by simp [loop], rfl⟩

def collect (a : A) (f : Fin n → Prog A) : Prog (Fin n → A) :=
  loop (fun _ => a) fun i v => (f i).bind fun y => ret (fun j => if j = i then y else v j)

def collectCost (n : Nat) (A : Type) [Reg A] (b : Nat) :=
  sizeBits (n+1) + n * width A + max b (width A + n * width A)

theorem collect_run {f : Fin n → Prog A} {x : Fin n → A} (a : A)
    (h : ∀ i, (f i).Runs b (x i)) : (collect a f).Runs (collectCost n A b) x := by
  let v := fun (k : Nat) (j : Fin n) => if j.val < k then x j else a
  have e : v n = x := funext fun j => ite_eq_left j.isLt
  unfold collect
  conv => rhs; rw [← e]
  apply loop_run (b := max b (width A + n * width A)) v (by funext; simp [v])
  intro i
  have hi : v (i.val+1) = fun j => if j = i then x i else v i.val j := by
    funext j
    by_cases hji : j = i
    · subst j; simp [v]
    · rw [ite_eq_right hji]; simp only [v, show j.val < i.val+1 ↔ j.val < i.val by omega]
  rw [hi]
  exact (h i).bind (ret_run _)

def every (f : Fin n → Prog Bool) : Prog Bool :=
  loop true fun i ok => (f i).bind fun v => ret (ok && v)

def testAll (x : Fin n → Bool) := (List.finRange n).all x

@[simp] theorem testAll_iff {x : Fin n → Bool} : testAll x = true ↔ ∀ i, x i = true := by
  simp [testAll, List.all_eq_true, List.mem_finRange]

theorem every_run {f : Fin n → Prog Bool} {x : Fin n → Bool}
    (h : ∀ i, (f i).Runs b (x i)) :
    (every f).Runs (sizeBits (n+1) + 1 + max b 2) (testAll x) := by
  let v := fun k : Nat => testAll fun i : Fin n => decide (k ≤ i.val) || x i
  have hv (k : Nat) : v k = true ↔ ∀ i : Fin n, i.val < k → x i = true := by
    simp only [v, testAll_iff, Bool.or_eq_true, decide_eq_true_eq]
    exact ⟨fun h i lt => (h i).resolve_left (by omega),
      fun h i => if hl : k ≤ i.val then Or.inl hl else Or.inr (h i (by omega))⟩
  have e : v n = testAll x := by apply Bool.eq_iff_iff.mpr; simp [hv]
  rw [← e, every]
  apply loop_run (b := max b 2) v ((hv 0).mpr (by intros; omega))
  intro i
  have hi : v (i.val+1) = (v i.val && x i) := by
    apply Bool.eq_iff_iff.mpr
    rw [hv, Bool.and_eq_true, hv]
    refine ⟨fun g => ⟨fun j l => g j (by omega), g i (by omega)⟩, ?_⟩
    rintro ⟨g, gi⟩ j l
    by_cases hj : j = i
    · exact hj ▸ gi
    · exact g j (by omega)
  rw [hi]
  exact (h i).bind (k := fun y => ret (v i.val && y)) (ret_run _)

#print axioms loop_run
#print axioms collect_run
#print axioms every_run

end CCV.HistoryVerifier.Prog
