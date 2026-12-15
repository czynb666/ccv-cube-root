import CCV.Registers.Columns

namespace CCV.Registers.Sweep

open CCV.Replay CCV.Generator

variable {d e : Nat} {p : List Bool} {q : Option Bool} {S : Nat}

private def choose (f : View → Bool) (k : Bool → Cmd) : Cmd := .branch f (k true) (k false)

private theorem choose_exec {f : View → Bool} {k : Bool → Cmd} {s t : Store}
    (h : Exec p q S (k (f (s.view q))) s t) : Exec p q S (choose f k) s t := by
  cases he : f (s.view q) <;> rw [he] at h
  · exact .no he h
  · exact .yes he h

private def prepend (b : Bool) (x : Col d) : Col (d+1)
  | ⟨0, _⟩ => b
  | ⟨i+1, h⟩ => x ⟨i, Nat.lt_of_succ_lt_succ h⟩

private theorem prepend_eta (x : Col (d+1)) : prepend (x 0) (fun i => x i.succ) = x := by
  funext ⟨i, _⟩
  cases i <;> rfl

/-- Static decision tree: the path to a leaf records all bits of one column. -/
private def readCol : (n : Nat) → (Col n → Cmd) → Cmd
  | 0, k => k Fin.elim0
  | n+1, k => choose (fun v => v.main.getD false) fun b =>
      .seq (.act fun _ => ⟨.stay, .pop, .keep⟩) (readCol n fun x => k (prepend b x))

private theorem readCol_exec (x : Col d) (k : Col d → Cmd) {u a b : List Bool} {t : Store}
    (hs : (List.ofFn x ++ a).length + b.length ≤ S)
    (hk : Exec p q S (k x) ⟨u, a, b⟩ t) :
    Exec p q S (readCol d k) ⟨u, List.ofFn x ++ a, b⟩ t := by
  induction d with
  | zero =>
    rw [readCol, List.ofFn_zero, List.nil_append]
    rwa [show x = Fin.elim0 from funext fun i => i.elim0] at hk
  | succ d ih =>
    rw [List.ofFn_succ, List.cons_append] at hs ⊢
    have ht : (List.ofFn (fun i : Fin d => x i.succ) ++ a).length + b.length ≤ S := by
      rw [List.length_cons] at hs; omega
    rw [readCol]
    refine choose_exec (.seq (.act hs ht)
      (ih (fun i => x i.succ) (fun y => k (prepend (x 0) y)) ht ?_))
    rwa [prepend_eta]

private def push (b : Bool) : Cmd := .act fun _ => ⟨.stay, .keep, .push b⟩

private def writeCol (c : Bool) : List Bool → Cmd
  | [] => push c
  | x :: xs => .seq (push x) (writeCol c xs)

private theorem writeCol_exec (c : Bool) (xs : List Bool) {u a b : List Bool}
    (hs : a.length + xs.length + b.length + 1 ≤ S) :
    Exec p q S (writeCol c xs) ⟨u, a, b⟩ ⟨u, a, c :: (xs.reverse ++ b)⟩ := by
  induction xs generalizing b with
  | nil =>
    exact .act (show a.length + b.length ≤ S by simp at hs; omega)
      (show a.length + (c :: b).length ≤ S by simpa [Nat.add_assoc] using hs)
  | cons x xs ih =>
    rw [List.length_cons] at hs
    have h := ih (b := x :: b) (by rw [List.length_cons]; omega)
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact .seq (.act (show a.length + b.length ≤ S by omega) h.start_le) h

private def step (r : Sweep d e) : Cmd :=
  readCol d fun x => choose (fun v => v.aux.getD false) fun c =>
    choose (fun v => v.param.getD false) fun y =>
      .seq (.act fun _ => ⟨.next, .keep, .pop⟩)
        (writeCol (r.next c x y) (List.ofFn (r.emit c x y)))

private theorem step_exec (r : Sweep d e) (c : Bool) (x : Col d) (u a b : List Bool)
    (hs : max d e + a.length + b.length + 1 ≤ S) :
    Exec p q S (step r) ⟨u, List.ofFn x ++ a, c :: b⟩
      ⟨u.tail, a, r.next c x (Param.digit u) ::
        ((List.ofFn (r.emit c x (Param.digit u))).reverse ++ b)⟩ := by
  have hw := writeCol_exec (p := p) (q := q) (S := S) (u := u.tail) (a := a) (b := b)
    (r.next c x (Param.digit u)) (List.ofFn (r.emit c x (Param.digit u)))
    (by rw [List.length_ofFn]; omega)
  refine readCol_exec x _ ?_ (choose_exec (choose_exec (.seq (.act ?_ hw.start_le) hw)))
  · rw [List.length_append, List.length_ofFn, List.length_cons]; omega
  · simp only [Store.cost, List.length_cons]; omega

private theorem pack_cons (x : Col d) (xs : List (Col d)) :
    pack (x :: xs) = List.ofFn x ++ pack xs := rfl

private theorem pack_length (xs : List (Col d)) : (pack xs).length = d * xs.length := by
  induction xs with
  | nil => simp [pack]
  | cons x xs ih =>
    rw [pack_cons, List.length_append, List.length_ofFn, ih, List.length_cons,
      Nat.mul_succ, Nat.add_comm]

private theorem has_col (x : Col d) (a : List Bool) (hd : 0 < d) :
    (List.ofFn x ++ a).head?.isSome = true := by
  cases d with
  | zero => omega
  | succ => rw [List.ofFn_succ, List.cons_append]; rfl

private theorem drop_tail (u : List Bool) (n : Nat) : u.drop (n+1) = u.tail.drop n := by
  cases u <;> simp

private def scan (r : Sweep d e) : Cmd := .loop (fun v => v.main.isSome) (step r)

/-- Each remaining column reserves `max d e` bits. A step frees its input
    before building its output, leaving the state above all reversed rows. -/
private theorem scan_exec (r : Sweep d e) (c : Bool) (xs : List (Col d)) (u b : List Bool)
    (hd : 0 < d) (hs : max d e * xs.length + b.length + 1 ≤ S) :
    Exec p q S (scan r) ⟨u, pack xs, c :: b⟩
      ⟨u.drop xs.length, [], r.flag c xs u :: ((pack (r.rows c xs u)).reverse ++ b)⟩ := by
  induction xs generalizing c u b with
  | nil => exact .stop rfl (by simpa [Store.cost, pack] using hs)
  | cons x xs ih =>
    rw [List.length_cons, Nat.mul_succ] at hs
    have h := step_exec (p := p) (q := q) (S := S) r c x u (pack xs) b (by
      rw [pack_length]
      have := Nat.mul_le_mul_right xs.length (Nat.le_max_left d e)
      omega)
    rw [pack_cons, rows, flag, pack_cons, List.reverse_append, List.append_assoc,
      List.length_cons, drop_tail]
    refine .more (has_col x _ hd) h (ih _ _ _ ?_)
    rw [List.length_append, List.length_reverse, List.length_ofFn]
    omega

private def finish : Cmd :=
  choose (fun v => v.aux.getD false) fun c =>
    .seq (.act fun _ => ⟨.stay, .keep, .pop⟩) (.seq Param.restoreRewind (push c))

private theorem finish_exec (c : Bool) (u a : List Bool) (hs : a.length + 1 ≤ S) :
    Exec p q S finish ⟨u, [], c :: a.reverse⟩ ⟨p, a, [c]⟩ := by
  have h := Param.restoreRewind_exec (p := p) (q := q) (S := S) u a (Nat.le_of_succ_le hs)
  exact choose_exec (.seq (.act (by simpa [Store.cost] using hs) h.start_le)
    (.seq h (.act h.end_le hs)))

/-- The two column widths are static. The number of columns is determined
    solely by exhaustion of the main stack. -/
def code (r : Sweep d e) (c : Bool) : Cmd := .seq (push c) (.seq (scan r) finish)

theorem code_exec (r : Sweep d e) (c : Bool) (xs : List (Col d))
    (hd : 0 < d) (hs : max d e * xs.length + 1 ≤ S) :
    Exec p q S (r.code c) ⟨p, pack xs, []⟩ ⟨p, pack (r.rows c xs p), [r.flag c xs p]⟩ := by
  have h := scan_exec (p := p) (q := q) (S := S) r c xs p [] hd hs
  rw [List.append_nil] at h
  have hi : (pack xs).length + 1 ≤ S := h.start_le
  exact .seq (.act (Nat.le_of_succ_le hi) hi)
    (.seq h (finish_exec _ _ _ (by simpa [Store.cost] using h.end_le)))

private theorem rows_length (r : Sweep d e) (c : Bool) (xs : List (Col d)) (u : List Bool) :
    (r.rows c xs u).length = xs.length := by
  induction xs generalizing c u with
  | nil => rfl
  | cons x xs ih => rw [rows, List.length_cons, ih, List.length_cons]

/-- For this code the initial state push and final stamped output already
    witness the full budget, including when the input has no columns. -/
theorem Scan.code_iff (r : Sweep d e) (c : Bool) (xs : List (Col d)) (hd : 0 < d) :
    Exec p q S (r.code c) ⟨p, pack xs, []⟩ ⟨p, pack (r.rows c xs p), [r.flag c xs p]⟩ ↔
      max d e * xs.length + 1 ≤ S := by
  refine ⟨fun h => ?_, r.code_exec c xs hd⟩
  rcases Nat.le_total d e with hde | hed
  · rw [Nat.max_eq_right hde]
    have ho : (pack (r.rows c xs p)).length + 1 ≤ S := h.end_le
    rwa [pack_length, rows_length] at ho
  · rw [Nat.max_eq_left hed, ← pack_length xs]
    cases h with
    | seq enter _ =>
      cases enter with
      | act _ ht => exact ht

#print axioms code_exec
#print axioms Scan.code_iff

end CCV.Registers.Sweep
