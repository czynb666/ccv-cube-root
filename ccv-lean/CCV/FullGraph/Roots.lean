import CCV.FullGraph.Program
import CCV.MixedRoots.Visible

namespace CCV.FullGraph.Packet
open IndexExpr Replay
open MixedRoots (Root scale)
open Encoding.Extra.Mixed (Data execute)

variable {m P k N e c d : Nat} (hn : 3 ≤ k+1)

/-- Zero requests the validity bit. Each further request identifies a
    logical row and its type or one-hot value, not an internal address. -/
def request : Root P N → Nat
  | .flag => 0
  | .kind t x => t.val * (N+7) + MixedRoots.Out.kindCol x + 1
  | .value t x => t.val * (N+7) + MixedRoots.Out.valueCol x + 1

theorem request_le (q : Root P N) : request q ≤ 2*P*(N+7) := by
  cases q with
  | flag => exact Nat.zero_le _
  | kind t x => exact Sharing.lane_bound t.isLt (MixedRoots.Out.kindCol_lt _ x)
  | value t x => exact Sharing.lane_bound t.isLt (MixedRoots.Out.valueCol_lt x)

theorem request_fit (e d m : Nat) (q : Root P (k+1)) : request q < (pack m P k+2)^rank e d := by
  let b := pack m P k+2
  have hs := (range m P k).1
  have hl : P+(k+1) ≤ scale m P (k+1) := Nat.le_max_left ..
  have h : 2 ≤ b := by unfold b; omega
  have hp : 2*P ≤ b^2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul h (by unfold b; omega)
  have hk : k+1+7 ≤ b^3 := by
    rw [Nat.pow_succ]
    have h4 : 4 ≤ b^2 := Nat.pow_le_pow_left h 2
    exact Nat.le_trans (by unfold b; omega) (Nat.mul_le_mul_right b h4)
  have hq := Nat.le_trans (request_le q) (Nat.mul_le_mul hp hk)
  rw [← Nat.pow_add] at hq
  exact Nat.lt_of_le_of_lt hq (Nat.pow_lt_pow_right h
    (Nat.lt_of_lt_of_le (by decide : 2+3 < 7) (Nat.le_max_left ..)))

private theorem archive (e m P : Nat) : ∃ src, outputs hn e m P =
    (MixedOut.outputB P k (MixedInput.pin m P (k+1)) src (offset e m P k)).out := by
  simp only [outputs,body,Sharing.seqB,MixedBoot.bank_size,rounds_size,offset]
  exact ⟨_,rfl⟩

def address (e m P k j : Nat) : Nat := if j < 1 then MixedInput.flag m P (k+1) else
  MixedRoots.Out.addr P (k+1) (offset e m P k) ((j-1)/(k+1+7)) ((j-1)%(k+1+7))

private theorem row_address {u : Nat} (j e m P k : Nat) (hu : u < k+1+7) :
    address e m P k (j*(k+1+7)+u+1) = MixedRoots.Out.addr P (k+1) (offset e m P k) j u := by
  rw [address,ite_eq_right (by omega),Nat.add_sub_cancel,(Sharing.lane_unpack j hu).1,
    (Sharing.lane_unpack j hu).2]

theorem address_eq (e m : Nat) (q : Root P (k+1)) :
    address e m P k (request q) = q.locate (outputs hn e m P) := by
  obtain ⟨src,h⟩ := archive hn e m P
  rw [h]
  cases q with
  | flag => rfl
  | kind j x =>
    rw [request,row_address _ _ _ _ _ (MixedRoots.Out.kindCol_lt _ x),Root.locate,MixedRoots.Out.kind_addr]
  | value j x =>
    rw [request,row_address _ _ _ _ _ (MixedRoots.Out.valueCol_lt x),Root.locate,MixedRoots.Out.value_addr]

def low (e : Nat) : Expr 1 :=
  let m := M.wk
  let p := Y.wk
  let k := K.wk
  let a := (k+1+7).term
  let j := Expr.idNo - 1
  .iteLt .idNo 1 (MixedRoots.Front.flag m p (k+1)).term
    (MixedRoots.Out.cell p (k+1) (FullGraph.Shape.origin e m p k)
      (.ofExpr (j/a)) (.ofExpr (j%a))).term

theorem low_eval (e m P k j : Nat) : (low e).eval (pack m P k) (arg j) = address e m P k j := by
  let z := pack m P k
  let r := arg j
  have hm : M.wk.val z r = m := (decode m P k).1
  have hp : Y.wk.val z r = P := (decode m P k).2.1
  have hk : K.wk.val z r = k := (decode m P k).2.2
  have hw : (K.wk+1+7).term.eval z r = k+1+7 :=
    ((K.wk+1+7).spec z r).trans (congrArg (fun t => t+1+7) hk)
  rw [low,Expr.eval,MixedRoots.Front.eval_flag,MixedRoots.Out.eval_cell]
  change (if j < 1 then MixedInput.flag (M.wk.val z r) (Y.wk.val z r) (K.wk.val z r+1) else
    MixedRoots.Out.addr (Y.wk.val z r) (K.wk.val z r+1)
      (offset e (M.wk.val z r) (Y.wk.val z r) (K.wk.val z r)) ((j-1)/(K.wk+1+7).term.eval z r)
      ((j-1)%(K.wk+1+7).term.eval z r)) = _
  rw [hm,hp,hk,hw]; rfl

def selector (e d : Nat) : Expr 1 := (top e d).wk + low e

theorem selector_eq (e d m : Nat) (q : Root P (k+1)) :
    (selector e d).eval (pack m P k) (arg (request q)) = q.locate (pins hn e d m P) := by
  change BuildCursor.val (pack m P k) (request q) (top e d).wk +
    (low e).eval (pack m P k) (arg (request q)) = _
  rw [wk,top_eq hn,low_eval,address_eq hn,pins,Root.rewire]; rfl

theorem visible (h : Budget e c) (hd : Depth c d) (m : Nat) (q : Root P (k+1)) :
    let j := q.locate (pins hn e d m P)
    j < (net hn e d m P).size ∧ ∀ xs, (net hn e d m P).eval xs j =
      (graph hn e m P).eval xs (q.locate (outputs hn e m P)) := by
  obtain ⟨hl,hu⟩ := q.within (physical hn h m P).2
  rw [pins,Root.rewire]
  exact BooleanGraph.pin_spec _ hl (Nat.le_trans hu (hd m P k))

private theorem checked {v : Sharing.Trace} {r : MixedOut.Archive N} {a t : Nat} {ρ : Sharing.Env}
    {b : Data m P N} (q : Root P N) (hf : v.val r.flag = false ↔ execute b = none)
    (hr : MixedInput.ok b = true → MixedOut.Reports v ρ a t b r) :
    (v.val r.flag && v.val (q.locate r)) = true ↔ ∃ s, execute b = some s ∧ q.Matches s := by
  cases hs : execute b with
  | none => simp [hf.mpr hs]
  | some s =>
    have ha : MixedInput.ok b = true := by
      cases he : MixedInput.ok b with
      | true => rfl
      | false => rw [(MixedInput.flag_reject b).mp he] at hs; contradiction
    have h := (hr ha).accepted hs
    have hx : v.val r.flag = true := h.flag.eval
    simp only [hx,Bool.true_and,Option.some.injEq,exists_eq_left']
    cases q with
    | flag => exact iff_true_intro hx
    | kind j t => exact (h.port j j.isLt).kind_iff t
    | value j x => exact (h.port j j.isLt).value_iff x

private theorem checked_graph {C : Dag} {r : MixedOut.Archive N} {t : Nat} {b : Data m P N}
    (q : Root P N) (hf : C.eval (List.ofFn b.bits) r.flag = false ↔ execute b = none)
    (hr : MixedInput.ok b = true → MixedOut.Reports (Sharing.dagTrace C (List.ofFn b.bits)) b.env C.size t b r) :
    (C.eval (List.ofFn b.bits) r.flag && C.eval (List.ofFn b.bits) (q.locate r)) = true ↔
      ∃ s, execute b = some s ∧ q.Matches s :=
  checked (v := Sharing.dagTrace C (List.ofFn b.bits)) (r := r) q hf hr

theorem correct (h : Budget e c) (hd : Depth c d) (b : Data m P (k+1)) (q : Root P (k+1)) :
    let v := (net hn e d m P).eval (List.ofFn b.bits)
    let r := pins hn e d m P
    (v r.flag && v (q.locate r)) = true ↔ ∃ s, execute b = some s ∧ q.Matches s := by
  have hf := (visible hn h hd m (Root.flag (P := P))).2 (List.ofFn b.bits)
  simp only [Root.locate] at hf
  dsimp only
  rw [hf,(visible hn h hd m q).2]
  exact checked_graph (C := graph hn e m P) (r := outputs hn e m P) (t := limit c m P k) (b := b)
    q (flag hn e b) (fun ha => (graph_spec hn h ha).2.2)

#print axioms request_fit
#print axioms address_eq
#print axioms selector_eq
#print axioms visible
#print axioms correct

end CCV.FullGraph.Packet
