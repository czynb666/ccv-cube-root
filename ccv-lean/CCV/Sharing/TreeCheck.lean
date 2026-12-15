import CCV.Sharing.TreeWide
import CCV.Sharing.Backend

namespace CCV.Sharing
open Words

/-- Read the result from the compiled DAG, including the prefix of `m` inputs. -/
structure TreeResult (m : Nat) (p : Build Bus) (n : Nat) (x : List Bool) (u d z : Nat) : Prop where
  size : (fromInputs m p).size = m+n
  safe : Safe m (p m)
  value : busValue (fromInputs m p) x u (p m).out = z
  bits : ∀ i, i < u → (p m).out i < (fromInputs m p).size ∧
    (fromInputs m p).depth ((p m).out i) ≤ d

def treeVars (a : Bus) : Word := fun i => .var (a i)

def treeInput (x : List Bool) (w : Nat) (a : Bus) : Nat := val (inputEnv x) w (treeVars a)

variable {m n w u d H h t : Nat} {a c : Bus} {f g : Nat → Bus}

private theorem treeVars_rep {v : Trace} {ρ : Env} (h : Rep v ρ m 0 m id Expr.var)
    (ha : ∀ i, i < w → a i < m) : Rep v ρ m 0 w a (treeVars a) := fun i hi => h _ (ha i hi)

private theorem treeResult_of_word {p : Build Bus} {x : List Bool} {y : Word} {z : Nat}
    (he : val (inputEnv x) u y = z)
    (hs : ∀ v, Rep v (inputEnv x) m 0 m id Expr.var →
      Spec v m p n (fun r => Rep v (inputEnv x) (m+n) (0+d) u r y)) :
    TreeResult m p n x u d z := by
  rw [Nat.zero_add] at hs
  obtain ⟨hn, safe, hv, hb⟩ := fromInputs_word hs
  exact ⟨hn, safe, hv.trans he, fun i hi => ⟨(hb i hi).1, (hb i hi).2.2⟩⟩

theorem shiftedPartialB_correct {i : Nat} (x : List Bool) (hi : i < w)
    (ha : ∀ j, j < w → a j < m) (hc : ∀ j, j < w → c j < m) :
    TreeResult m (shiftedPartialB w i a c) (shiftedPartialN w) x (2*w) shiftedPartialD
      (treeInput x w a * (2^i * (inputEnv x (c i)).toNat)) := by
  refine treeResult_of_word (val_shiftedPartial (inputEnv x) hi (treeVars a) (treeVars c)) ?_
  exact fun _ r => shiftedPartialB_spec hi (treeVars_rep r ha) (treeVars_rep r hc)

theorem mulWordB_correct (x : List Bool) (hw : 2*w ≤ 2^H) (hh : w ≤ 2^h)
    (ha : ∀ i, i < w → a i < m) (hc : ∀ i, i < w → c i < m) :
    TreeResult m (mulWordB H h w a c) (mulWordN H h w) x (2*w) (mulWordD H h)
      (treeInput x w a * treeInput x w c) := by
  refine treeResult_of_word (val_mulWord (inputEnv x) (Bits.adds hw) hh (treeVars a) (treeVars c)) ?_
  exact fun _ r => mulWordB_spec H h (treeVars_rep r ha) (treeVars_rep r hc)

theorem timesB_correct (x : List Bool) (hw : 2*w ≤ 2^H)
    (ha : ∀ i, i < w → a i < m) (hc : ∀ i, i < w → c i < m) :
    TreeResult m (timesB H w a c) (timesN H w) x (2*w) (timesD H)
      (treeInput x w a * treeInput x w c) :=
  mulWordB_correct (h := H) x hw (by omega) ha hc

theorem sumTreeB_correct (x : List Bool) (hw : w ≤ 2^H) (hn : n ≤ 2^t)
    (hf : ∀ i, i < n → ∀ j, j < w → f i j < m) :
    TreeResult m (sumTreeB H t w n f) (sumTreeN H t w) x w (sumTreeD H t)
      (natSum n (fun i => treeInput x w (f i)) % 2^w) := by
  refine treeResult_of_word (val_sumTree (inputEnv x) (Bits.adds hw) hn (fun i => treeVars (f i))) ?_
  exact fun _ r => sumTreeB_spec H t (fun i hi => treeVars_rep r (hf i hi))

theorem sumWideB_correct (x : List Bool) (hw : w+t ≤ 2^H) (hn : n ≤ 2^t)
    (hf : ∀ i, i < n → ∀ j, j < w → f i j < m) :
    TreeResult m (sumWideB H t w n f) (sumWideN H t w) x (w+t) (sumWideD H t)
      (natSum n (fun i => treeInput x w (f i))) := by
  refine treeResult_of_word (val_sumWide (inputEnv x) (Bits.adds hw) hn (fun i => treeVars (f i))) ?_
  exact fun _ r => sumWideB_spec H t (fun i hi => treeVars_rep r (hf i hi))

theorem dotWordB_correct (x : List Bool) (hw : 2*w+t ≤ 2^H) (hh : w ≤ 2^h) (hn : n ≤ 2^t)
    (hf : ∀ i, i < n → ∀ j, j < w → f i j < m) (hg : ∀ i, i < n → ∀ j, j < w → g i j < m) :
    TreeResult m (dotWordB H h t w n f g) (dotWordN H h t w n) x (2*w+t) (dotWordD H h t)
      (natSum n (fun i => treeInput x w (f i) * treeInput x w (g i))) := by
  refine treeResult_of_word (val_dotWord (inputEnv x) (Bits.adds (by omega)) (Bits.adds hw)
    hh hn (fun i => treeVars (f i)) (fun i => treeVars (g i))) ?_
  exact fun _ r => dotWordB_spec H h t (fun i hi => treeVars_rep r (hf i hi))
    (fun i hi => treeVars_rep r (hg i hi))

theorem prodTreeB_correct (x : List Bool) (hw : 2*w ≤ 2^H) (hh : w ≤ 2^h) (hn : n ≤ 2^t)
    (hf : ∀ i, i < n → ∀ j, j < w → f i j < m) :
    TreeResult m (prodTreeB H h t w n f) (prodTreeN H h t w) x w (prodTreeD H h t)
      (natProd n (fun i => treeInput x w (f i)) % 2^w) := by
  refine treeResult_of_word (val_prodTree (inputEnv x) (Bits.adds hw) hh hn
    (fun i => treeVars (f i))) ?_
  exact fun _ r => prodTreeB_spec H h t (fun i hi => treeVars_rep r (hf i hi))

theorem prodWideB_correct (x : List Bool) (hu : 2*u ≤ 2^H) (hh : u ≤ 2^h) (hn : n ≤ 2^t)
    (hp : 0 < u) (hw : w*n ≤ u) (hf : ∀ i, i < n → ∀ j, j < w → f i j < m) :
    TreeResult m (prodWideB H h t u w n f) (prodWideN H h t u) x u (prodWideD H h t)
      (natProd n (fun i => treeInput x w (f i))) := by
  refine treeResult_of_word (val_prodWide (inputEnv x) (Bits.adds hu) hh hn hp hw
    (fun i => treeVars (f i))) ?_
  exact fun _ r => prodWideB_spec H h t u (fun i hi => treeVars_rep r (hf i hi))

/-- Both scale factors are generated without external inputs or precomputed power bits. -/
theorem scalePowerB_correct (j : Nat) (c : Bool) :
    TreeResult 0 (scalePowerB j c) (scalePowerN j) [] (4*j+1) (scalePowerD j) ((8+c.toNat)^j) := by
  refine treeResult_of_word (val_scalePower (inputEnv []) j c) ?_
  rw [Nat.zero_add (scalePowerD j)]
  exact fun _ _ => scalePowerB_spec j c

set_option maxRecDepth 4096 in
/-- Each row reuses one multiplier bit. The final adder reads both
    earlier adder roots through absolute addresses, including the padded half. -/
theorem tree_routing_check :
    let p := timesB 2 2 id (fun i => 2+i) 4
    p.size = 6139 ∧ p.gate 1 = .bin .and 0 2 ∧ p.gate 2 = .bin .and 1 2 ∧
    p.gate 4 = .bin .and 0 3 ∧ p.gate 5 = .bin .and 1 3 ∧
    p.gate 4221 = .bin .and 521 521 ∧ p.gate 4348 = .bin .and 2565 2565 ∧
    p.out 0 = 4609 ∧ p.out 3 = 6142 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

#print axioms shiftedPartialB_correct
#print axioms mulWordB_correct
#print axioms timesB_correct
#print axioms sumTreeB_correct
#print axioms sumWideB_correct
#print axioms dotWordB_correct
#print axioms prodTreeB_correct
#print axioms prodWideB_correct
#print axioms scalePowerB_correct
#print axioms tree_routing_check

end CCV.Sharing
