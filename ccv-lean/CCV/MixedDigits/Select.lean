import CCV.MixedDigits.Dictionary
import CCV.MixedProbe.Wires

namespace CCV.MixedDigits.Dictionary
open MixedInput MixedProbe Encoding.Extra.Mixed Words Sharing
open MixedSchedule.Route (PanelWires)

variable {m P k z d : Nat} {v : Trace} {b : Data m P (k+1)} {ρ : Env}
    {x y : Fin (k+1)} {f : Test k} {raw bits : Bus} {panel : RowLayout.Grid}

/-- A virtual address, not the bit stored at that address. -/
def source (m : Nat) (x y : Fin (k+1)) (r : Fin P) (u : Fin 17) :=
  readWords m P r x y fun a s t =>
  fields m P (k+1) r fun c z p q =>
    .var (span m P (k+1) + key (radix m P (k+1)) u a s t c z p q)

def selector (m P i : Nat) (x y : Fin (k+1)) (empty : Bool) :=
  if P = 0 then Expr.lit empty
  else route m P (k+1) i empty (source m x y)

def Answers (m P : Nat) (x y : Fin (k+1)) (f : Test k) (ρ : Env) : Prop :=
  ∀ u, u < count m P (k+1) → ρ (span m P (k+1) + u) = f (recover x y (radix m P (k+1)) u)

theorem selector_eval (hc : Connected b ρ) (ha : Answers m P x y f ρ)
    (hb : ok b = true) (hf : Locality x y f) (i : Nat) :
    (selector m P i x y (f none)).eval ρ = f (assembled b)[i]? := by
  rw [selector]
  split
  · subst P; simp [Expr.eval, assembled]
  refine route_eval hc hb i f ?_
  intro r u
  rw [source, readWords_eval hc.raw r, fields_eval hc r, Expr.eval]
  obtain ⟨hlt, he⟩ := actual_spec b hf hb r u
  exact (ha _ hlt).trans he

theorem selector_depth (m P i : Nat) (x y : Fin (k+1)) (empty : Bool) :
    (selector m P i x y empty).depth ≤ height m P (k+1) := by
  rw [selector]
  split
  · exact Nat.zero_le _
  next hn =>
    refine Nat.le_trans (route_depth ?_) (room m (k+1) hn)
    intro r u
    apply readWords_depth
    intro a s t
    exact fields_depth _ _ _ _ (fun _ _ _ _ => Nat.le_refl 0)

def bound (m P n : Nat) := span m P n + count m P n
def wires (m P n : Nat) (raw : Bus) (panel : RowLayout.Grid) (bits : Bus) : Bus := fun u =>
  if u < span m P n then cables m P n raw panel u else bits (u - span m P n)

def ValidBits (v : Trace) (z d m P : Nat) (x y : Fin (k+1)) (f : Test k) (bits : Bus) :=
  ∀ u, u < count m P (k+1) → v.val (bits u) = f (recover x y (radix m P (k+1)) u) ∧
    bits u < z ∧ v.dep (bits u) ≤ d

private theorem linked (hr : Rep v b.env z d (inputs m P (k+1)) raw Expr.var)
    (hp : PanelWires v b.env z d b panel) (ht : ValidBits v z d m P x y f bits) :
    let N := bound m P (k+1)
    let a := wires m P (k+1) raw panel bits
    let σ := v.val ∘ a
    Rep v σ z d N a Expr.var ∧ Connected b (RowLayout.truncate N σ) ∧
      Answers m P x y f (RowLayout.truncate N σ) := by
  intro N a σ
  have ha {i} (hi : i < span m P (k+1)) : i < N := Nat.lt_of_lt_of_le hi (Nat.le_add_right ..)
  have hr' (i) (hi : i < inputs m P (k+1)) : a i = raw i := by
    have h := Nat.lt_of_lt_of_le hi (Nat.le_add_right _ (MixedInput.width P))
    simp only [a, wires, span, ite_eq_left h, cables, ite_eq_left hi]
  have hu (u) : a (span m P (k+1) + u) = bits u := by
    simp only [a, wires, ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ u)), Nat.add_sub_cancel_left]
  have cell (i) (hi : i < bands P) (j) (hj : j < pitch P) :
      addr m P (k+1) i j < span m P (k+1) ∧ a (addr m P (k+1) i j) = panel i j := by
    have hl : addr m P (k+1) i j < span m P (k+1) := Nat.add_lt_add_left (lane_bound hi hj) _
    have ge : ¬ addr m P (k+1) i j < inputs m P (k+1) := Nat.not_lt.mpr (Nat.le_add_right ..)
    obtain ⟨row, col⟩ := lane_unpack i hj
    refine ⟨hl, ?_⟩
    unfold a
    rw [wires, ite_eq_left hl, cables, ite_eq_right ge, addr, Nat.add_sub_cancel_left, index, row, col]
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · intro i hi
    suffices a i < z ∧ v.dep (a i) ≤ d from ⟨this.1, rfl, this.2⟩
    by_cases hs : i < span m P (k+1)
    · by_cases he : i < inputs m P (k+1)
      · rw [hr' i he]; exact ⟨(hr i he).lt, (hr i he).depth⟩
      let l := i - inputs m P (k+1)
      have hw : l < bands P * pitch P := by unfold l; unfold span MixedInput.width at hs; omega
      have pos : 0 < pitch P := Nat.succ_pos _
      have bit := hp _ ((Nat.div_lt_iff_lt_mul pos).mpr hw) _ (Nat.mod_lt l pos)
      simp only [a, wires, ite_eq_left hs, cables, ite_eq_right he]
      exact ⟨bit.lt, bit.depth⟩
    · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hs)
      have h := Nat.lt_of_add_lt_add_left hi
      rw [hu u]
      exact (ht u h).2
  · intro i hi
    have hl := ha (Nat.lt_of_lt_of_le hi (Nat.le_add_right ..))
    simp only [RowLayout.truncate, ite_eq_left hl, σ, Function.comp_apply, hr' i hi]
    exact (hr i hi).eval
  · intro i hi j hj
    obtain ⟨hl, he⟩ := cell i hi j hj
    simp only [RowLayout.truncate, ite_eq_left (ha hl), σ, Function.comp_apply, he]
    exact (hp i hi j hj).eval
  · intro u h
    have hl : span m P (k+1)+u < N := Nat.add_lt_add_left h _
    simp only [RowLayout.truncate, ite_eq_left hl, σ, Function.comp_apply, hu u]
    exact (ht u h).1

def readB (m P i : Nat) (x y : Fin (k+1)) (empty : Bool)
    (raw : Bus) (panel : RowLayout.Grid) (bits : Bus) : Build Nat :=
  patch (height m P (k+1))
    (Encoding.Circuit.clip (bound m P (k+1)) (selector m P i x y empty))
    (wires m P (k+1) raw panel bits)

theorem read_spec {empty : Bool} (hb : ok b = true) (hf : Locality x y f) (he : empty = f none)
    (hr : Rep v b.env z d (inputs m P (k+1)) raw Expr.var)
    (hp : PanelWires v b.env z d b panel) (ht : ValidBits v z d m P x y f bits) (i : Nat) :
    Spec v z (readB m P i x y empty raw panel bits) (MixedProbe.cost m P (k+1)) (fun r =>
      Bit v b.env (z+MixedProbe.cost m P (k+1)) (d+delay m P (k+1)) r (.lit (f (assembled b)[i]?))) := by
  subst empty
  obtain ⟨hw,hc,ha⟩ := linked hr hp ht
  have hm := (RowLayout.clip_refs (bound m P (k+1)) (selector m P i x y (f none))).models hw
  have hd := selector_depth m P i x y (f none)
  rw [← Encoding.Circuit.clip_depth (bound m P (k+1))] at hd
  apply (patch_spec hm hd).map
  intro r h
  refine ⟨h.lt, ?_, by rw [delay, ← Nat.add_assoc]; exact h.depth⟩
  rw [h.eval, RowLayout.clip_val, selector_eval hc ha hb hf, Expr.eval]

#print axioms selector_eval
#print axioms selector_depth
#print axioms read_spec
end CCV.MixedDigits.Dictionary
