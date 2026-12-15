import CCV.MixedSchedule.BootDag

namespace CCV.MixedSchedule.Boot

open Words Sharing
open MixedInput (inputs ok)
open Encoding.Extra.Mixed (Data)

variable {a m P b k : Nat} (hn : 3 ≤ a+1) {v : Trace} {ρ : Env}

abbrev Ports := Nat → Nat → Bus

def count (m P N : Nat) := pad P * (N * cost m P N)

private def slotB (m P i c : Nat) : Build Bus :=
  if h : i < pad P ∧ c < a+1 then coordinateB hn m ⟨i,h.1⟩ ⟨c,h.2⟩ else pureB id

/-- The two parallel dimensions allocate independent coordinate circuits, all
    reading only the original input prefix. -/
def plan (m P : Nat) : Build Ports :=
  parB (pad P) ((a+1)*cost m P (a+1)) fun i =>
    parB (a+1) (cost m P (a+1)) (slotB hn m P i)

private theorem lane_end {i n : Nat} (hi : i < n) (b s : Nat) : b+i*s+s ≤ b+n*s := by
  rw [Nat.add_assoc, ← Nat.succ_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _

def Output (m P : Nat) (v : Trace) (ρ : Env) (endPos : Nat) (z : Ports) :=
  ∀ (i : Fin (pad P)) (c : Fin (a+1)), Rep v ρ endPos (depth m P (a+1)) (width P (a+1))
    (z i.val c.val) (expr hn m i c)

theorem plan_spec (hi : Rep v ρ (inputs m P (a+1)) 0 (inputs m P (a+1)) id Expr.var)
    (hb : inputs m P (a+1) ≤ b) :
    Spec v b (plan hn m P) (count m P (a+1)) (Output hn m P v ρ (b+count m P (a+1))) := by
  let s := cost m P (a+1)
  let Q (i c : Nat) (r : Bus) := ∀ (hi : i < pad P) (hc : c < a+1),
    Rep v ρ (b+count m P (a+1)) (depth m P (a+1)) (width P (a+1)) r
      (expr hn m ⟨i,hi⟩ ⟨c,hc⟩)
  have row (i : Nat) (hi' : i < pad P) : Spec v (b+i*((a+1)*s))
      (parB (a+1) s (slotB hn m P i)) ((a+1)*s) (fun z => ∀ c, c < a+1 → Q i c (z c)) := by
    apply Spec.par (Q i)
    intro c hc
    rw [slotB, dite_eq_left ⟨hi',hc⟩]
    have hbase : inputs m P (a+1) ≤ b+i*((a+1)*s)+c*s := by omega
    apply (coordinate_spec hn ⟨i,hi'⟩ ⟨c,hc⟩ hi hbase).map
    intro z hz _ _
    exact hz.mono (Nat.le_trans (lane_end hc (b+i*((a+1)*s)) s)
      (lane_end hi' b ((a+1)*s))) (Nat.le_refl _)
  apply (Spec.par (fun i (z : Nat → Bus) => ∀ c, c < a+1 → Q i c (z c)) row).map
  exact fun _ h i c => h i.val i.isLt c.val c.isLt i.isLt c.isLt

def circuit (m P : Nat) := fromInputs (inputs m P (a+1)) (plan hn m P)

def pin (m : Nat) (i : Fin (pad P)) (c : Fin (a+1)) (k : Nat) :=
  (plan hn m P (inputs m P (a+1))).out i.val c.val k

/-- Direct address of a low output wire; no traversal of the grid computation. -/
def laneRoot (b w h k : Nat) :=
  let t := 2*w+1
  root (b + slots h + w*slots h + w*slots h + unitN w + gridN w + lowN t + unitN t +
    subN (Bits.rounds t) t + k*slots 3) 3

private theorem pack_root (w b k : Nat) (a : SignedBus) :
    (packB w a b).out k = root (b + lowN (w+1) + unitN (w+1) +
      subN (Bits.rounds (w+1)) (w+1) + k*slots 3) 3 := rfl

private theorem lane_root (w p h b k : Nat) (x : Bits.Signed) (y : Word) :
    (laneB w p h x y b).out k = laneRoot b w h k := by
  simp only [laneB, seqB, unitB_size, gridB_size, pack_root]
  rfl

theorem pin_address (m : Nat) (i : Fin (pad P)) (c : Fin (a+1)) (k : Nat) :
    pin hn m i c k = laneRoot (inputs m P (a+1) + i.val*((a+1)*cost m P (a+1)) +
      c.val*cost m P (a+1)) (width P (a+1)) (fieldDepth m P (a+1)) k := by
  let z := inputs m P (a+1) + i.val*((a+1)*cost m P (a+1)) + c.val*cost m P (a+1)
  change (slotB hn m P i.val c.val z).out k = _
  rw [slotB, dite_eq_left (And.intro i.isLt c.isLt)]
  exact lane_root _ _ _ _ _ _ _

/-- Size, safety and all output wires hold for every input, before the acceptance test. -/
theorem compiled (m P : Nat) (xs : List Bool) :
    let C := circuit hn m P
    let L := inputs m P (a+1)
    C.inputs = L ∧ C.size = L + count m P (a+1) ∧ Safe L (plan hn m P L) ∧
      ∀ (i : Fin (pad P)) (c : Fin (a+1)) (k : Nat), k < width P (a+1) →
        pin hn m i c k < C.size ∧ C.depth (pin hn m i c k) ≤ depth m P (a+1) ∧
        C.eval xs (pin hn m i c k) = (expr hn m i c k).eval (inputEnv xs) := by
  let L := inputs m P (a+1)
  obtain ⟨hs, hsafe, _, hout⟩ := fromInputs_spec (m := L) (x := xs) (p := plan hn m P)
    (n := count m P (a+1)) (Q := fun v => Output hn m P v (inputEnv xs) (L+count m P (a+1)))
    (fun _ hi => plan_spec hn hi (Nat.le_refl _))
  refine ⟨rfl, hs, hsafe, ?_⟩
  intro i c k hk
  have z := hout i c k hk
  exact ⟨Nat.lt_of_lt_of_le z.lt (Nat.le_of_eq hs.symm), z.depth, z.eval⟩

theorem pin_eq {u : Data m P (a+1)} (ha : ok u = true) (i : Fin (pad P)) (c : Fin (a+1))
    (hk : k < width P (a+1)) :
    (circuit hn m P).eval (List.ofFn u.bits) (pin hn m i c k) = (bank hn u i c).getLsbD k := by
  have h := ((compiled hn m P (List.ofFn u.bits)).2.2.2 i c k hk).2.2
  rw [MixedInput.input_eq u, expr_eq hn ha i c hk] at h
  exact h

def generated (m P : Nat) (xs : List Bool) : Bank P (a+1) :=
  fun i c => word (width P (a+1)) fun k => (circuit hn m P).eval xs (pin hn m i c k)

theorem generated_bank (u : Data m P (a+1)) (ha : ok u = true) :
    generated hn m P (List.ofFn u.bits) = bank hn u := by
  funext i c
  exact word_eq _ _ (fun _ hk => pin_eq hn ha i c hk)

theorem generated_eq (u : Data m P (a+1)) (ha : ok u = true) :
    generated hn m P (List.ofFn u.bits) =
      fun i => packCell P (rounded P ((MixedInput.boot hn u)[i.val]?.join)) :=
  (generated_bank hn u ha).trans (bank_eq hn u ha)

section Families

variable {M R N A : Nat → Nat}

private theorem short_multiple {f : Nat → Nat} (hf : Sharing.Short f) (k : Nat) :
    Sharing.Short (fun l => k * f l) := by
  induction k with
  | zero => simp only [Nat.zero_mul]; exact Sharing.Short.const 0
  | succ k ih => simp only [Nat.succ_mul]; exact ih.add hf

theorem fieldDepth_short (hm : Poly M) (hr : Poly R) (hn : Poly N) :
    Sharing.Short (fun l => fieldDepth (M l) (R l) (N l)) := by
  have hs := ((((Poly.const 15).add hm).add hr.twice).add hn).bits
  exact (((short_multiple hs 32).add (Sharing.Short.const 96)).add (Sharing.Short.const 8)).add hs

/-- The work width is the shared bank width, not a second arithmetic-width hypothesis. -/
theorem size_poly (hm : Poly M) (hr : Poly R) (ha : Poly A) (hd : ∀ l, 3 ≤ A l + 1) :
    Poly (fun l => (circuit (hd l) (M l) (R l)).size) := by
  let N := fun l => A l + 1
  have hn : Poly N := ha.add (Poly.const 1)
  have hs := ((((Poly.const 15).add hm).add hr.twice).add hn).bits
  have hi : Poly (fun l => inputs (M l) (R l) (N l)) :=
    hm.add (hs.poly.mul ((hn.add (Poly.const 5)).mul hr))
  have hp : Poly (fun l => pad (R l)) := by
    apply ((Poly.const 1).add ((Poly.const 17).mul hr)).of_le
    intro l; unfold pad; omega
  have hstage : Poly (fun l => stages (R l)) := by
    apply ((Poly.const 4096).mul (hr.add (Poly.const 1))).of_le
    intro l
    apply Nat.mul_le_mul_left
    apply Capacity.blocks_le.mpr
    have h := Nat.pow_le_pow_right (Nat.succ_pos (R l)) (by decide : 1 ≤ 3)
    rw [Nat.pow_one] at h
    exact h
  have he : Poly (fun l => ell (R l) (N l)) := by
    apply ((((hp.mul hn).add hn).add hstage).add (Poly.const 8)).of_le
    intro l
    rw [ell, Series.rounds_spec]
    exact Nat.le_of_lt Nat.lt_two_pow_self
  have hw : Poly (fun l => width (R l) (N l)) :=
    (((Poly.const 8).mul ((hstage.add he).add (Poly.const 4))).add
      (hstage.add (Poly.const 4))).add (Poly.const 2)
  have hc := laneN_poly hw (fieldDepth_short hm hr hn)
  exact (hi.add (hp.mul (hn.mul hc))).of_le fun l =>
    Nat.le_of_eq (compiled (hd l) (M l) (R l) []).2.1

end Families

#print axioms bank_eq
#print axioms plan_spec
#print axioms pin_address
#print axioms compiled
#print axioms pin_eq
#print axioms generated_bank
#print axioms generated_eq
#print axioms fieldDepth_short
#print axioms size_poly

end CCV.MixedSchedule.Boot
