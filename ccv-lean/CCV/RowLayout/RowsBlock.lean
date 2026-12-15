import CCV.RowLayout.Base

namespace CCV.RowLayout.Rows

open Model Words Sharing Lift.Scalar Encoding

abbrev Segment := List (Lift.Row lang)

/-- The rows appended by a record, with absolute addresses and no alias rows. -/
def segment (x : Env) (out : Nat → Option Nat) (k : Nat) : BGate → Segment
  | .pad | .drop _ | .copy _ => []
  | .input a => [.src (x a)]
  | .const b => [.src b]
  | .neg p => [.un () ((out p).getD 0)]
  | .cmp p q => comparator k ((out p).getD 0) ((out q).getD 0)

private theorem snoc (x : Env) (gs : List BGate) (g : BGate) :
    (net x (gs ++ [g])).rows = (net x gs).rows ++
      segment x (net x gs).ports.out (net x gs).rows.length g := by
  cases g <;> simp [net, Lift.compile_snoc, Lift.Net.append, Lift.Block.flatten,
    Lift.appendOne, emit, meetExpr, joinExpr, Lift.Expr.flatten, segment, comparator]

variable {w n m i j p k d : Nat} {ρ x : Env} {gs : List BGate} {g : BGate} {t : Table}

/-- Every referenced port predates this record, so the final archive suffices. -/
theorem step (a : Raw w n m ρ x gs) (e : gs[j]? = some g) :
    (net x (gs.take (j+1))).rows = (net x (gs.take j)).rows ++
      segment x (net x gs).ports.out (net x (gs.take j)).rows.length g := by
  have hj := (List.getElem?_eq_some_iff.mp e).1
  have prev := (Lift.compile_prefix BGate.refs (emit x) (gs.take j) (gs.drop j)).2
  rw [List.take_append_drop, List.length_take, Nat.min_eq_left (Nat.le_of_lt hj)] at prev
  have old (p : Nat) (hp : p ∈ g.refs) :
      (net x gs).ports.out p = (net x (gs.take j)).ports.out p :=
    prev p (a.legal.ref_lt e hp)
  rw [List.take_add_one, e, Option.toList_some, snoc]
  cases g with
  | neg p => rw [segment, segment, old p (by simp [BGate.refs])]
  | cmp p q => rw [segment, segment, old p (by simp [BGate.refs]), old q (by simp [BGate.refs])]
  | _ => rfl

/-- Select a payload using the row address encoded by a one-hot mask. -/
def lookup (n : Nat) (mask value : Nat → Expr) : Expr :=
  anyTree (11*n) fun r => .and (mask r) (value r)

theorem lookup_eval {mask : Nat → Expr} (hk : k < 11*n)
    (hm : ∀ r, r < 11*n → ((mask r).eval ρ = true ↔ k = r)) (value : Nat → Expr) :
    (lookup n mask value).eval ρ = (value k).eval ρ := by
  apply Bool.eq_iff_iff.mpr
  simp only [lookup, eval_anyTree, Expr.eval, Bool.and_eq_true]
  constructor
  · rintro ⟨r, hr, h, hv⟩
    rwa [(hm r hr).mp h]
  · exact fun h => ⟨k, hk, (hm k hk).mpr rfl, h⟩

theorem lookup_depth {mask value : Nat → Expr} (w n m : Nat)
    (hm : ∀ r, (mask r).depth ≤ d) (hv : ∀ r, (value r).depth ≤ d) :
    (lookup n mask value).depth ≤ d + 1 + (height w n m + 3) := by
  have hn : 11*n ≤ 2 ^ (height w n m + 3) := by
    rw [Nat.pow_add]
    have := height_spec w n m
    omega
  exact depth_anyTree_of_le hn fun r _ => Nat.succ_le_succ (Nat.max_le.mpr ⟨hm r, hv r⟩)

private theorem parent_eval (a : Raw w n m ρ x gs) (hp : Ports n ρ t (net x gs).ports.out)
    (e : gs[j]? = some g) (h : p ∈ g.refs) (value : Nat → Expr) :
    (lookup n (t p) value).eval ρ = (value (((net x gs).ports.out p).getD 0)).eval ρ := by
  obtain ⟨l, f, el, _, prod⟩ := (a.legal.1 j g e).2 p h
  obtain ⟨u, hu⟩ := (bRun_iff_legal x gs).mpr a.legal
  obtain ⟨b, hb⟩ := ((bRun_shape hu).2.2.2 p).mpr ⟨l, f, el, prod⟩
  let unitAlg : Lift.Alg lang Unit := ⟨fun _ => (), fun _ _ => (), fun _ _ _ => ()⟩
  have compiled := (template x).realize unitAlg (bRun_iff_trace.mp hu)
  obtain ⟨r, hr, hl, _⟩ := (compiled.port p).address hb
  change (net x gs).ports.out p = some r at hr
  have bound : r < 11*n := Nat.lt_of_lt_of_le hl (by rw [← a.parsed.length]; exact row_bound x gs)
  rw [hr, Option.getD_some]
  apply lookup_eval bound
  intro v hv
  rw [hp p ((a.parsed.bounded j g e).2 p h) v hv, hr, Option.some.injEq]

/-- `observe` sees only constant templates. External loads and parent indices
    select between their precomputed observations using actual wires. -/
def inspect (w n : Nat) (t : Table) (k : Nat) (observe : Segment → Bool) : BGate → Expr
  | .pad | .drop _ | .copy _ => .lit (observe [])
  | .input a =>
    let b := Expr.var (n * stride w + a)
    .or (.and b (.lit (observe [.src true]))) (.and (.not b) (.lit (observe [.src false])))
  | .const b => .lit (observe [.src b])
  | .neg p => lookup n (t p) fun r => .lit (observe [.un () r])
  | .cmp p q => lookup n (t p) fun r => lookup n (t q) fun v =>
      .lit (observe (comparator k r v))

theorem inspect_eval (a : Raw w n m ρ x gs) (hp : Ports n ρ t (net x gs).ports.out)
    (e : gs[j]? = some g) (k : Nat) (observe : Segment → Bool) :
    (inspect w n t k observe g).eval ρ = observe (segment x (net x gs).ports.out k g) := by
  cases g with
  | input b =>
    simp only [inspect, Expr.eval, a.ext b (a.parsed.inputs j b e), segment]
    cases x b <;> simp
  | neg p => rw [inspect, parent_eval a hp e (p := p) (by simp [BGate.refs])]; rfl
  | cmp p q =>
    rw [inspect, parent_eval a hp e (p := p) (by simp [BGate.refs]),
      parent_eval a hp e (p := q) (by simp [BGate.refs])]
    rfl
  | _ => rfl

theorem inspect_depth (ht : ∀ p r, (t p r).depth ≤ 0) (w n m k : Nat)
    (observe : Segment → Bool) (g : BGate) :
    (inspect w n t k observe g).depth ≤ 2 * height w n m + 8 := by
  cases g with
  | input b => simp only [inspect, Expr.depth]; omega
  | neg p =>
    rw [inspect]
    exact Nat.le_trans (lookup_depth w n m (ht p) (fun _ => Nat.le_refl 0)) (by omega)
  | cmp p q =>
    rw [inspect]
    refine Nat.le_trans (lookup_depth (d := height w n m + 4) w n m
      (fun r => Nat.le_trans (ht p r) (Nat.zero_le _)) ?_) (by omega)
    intro r
    exact Nat.le_trans (lookup_depth w n m (ht q) (fun _ => Nat.le_refl 0)) (by omega)
  | _ => exact Nat.zero_le _

#print axioms step
#print axioms inspect_eval
#print axioms inspect_depth

end CCV.RowLayout.Rows
