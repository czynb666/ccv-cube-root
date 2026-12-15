import CCV.Encoding.Catalog
import CCV.Encoding.CodecRow
import CCV.Encoding.Tree

namespace CCV.Encoding

open Model Words

def scale (w n m : Nat) := w + 2*n + m + 3

def height (w n m : Nat) := (scale w n m).log2 + 1

theorem height_spec (w n m : Nat) : w + 2*n + m + 3 < 2 ^ height w n m :=
  Nat.lt_log2_self

def isRow (w i : Nat) (g : BGate) : Expr :=
  let r := encodeRow g
  .and (eqBits (i * stride w) 3 r.tag)
    (.and (eqBits (i * stride w + 3) w r.p) (eqBits (i * stride w + 3 + w) w r.q))

theorem eval_isRow (ρ : Nat → Bool) (w i : Nat) (g : BGate) :
    (isRow w i g).eval ρ = true ↔ (readRow w i ρ).decode = some g := by
  simp only [isRow, Expr.eval, Bool.and_eq_true, eval_eqBits, Row.decode_eq_some_iff]
  cases he : encodeRow g with
  | mk t p q => simp only [readRow, Row.mk.injEq]

theorem depth_isRow (w n m i : Nat) (g : BGate) :
    (isRow w i g).depth ≤ height w n m + 3 := by
  have hh := height_spec w n m
  have hw : w ≤ 2 ^ height w n m := by omega
  have ht := depth_eqBits_of_le (i * stride w) 3 (encodeRow g).tag
    (show 3 ≤ 2 ^ height w n m by omega)
  have hp := depth_eqBits_of_le (i * stride w + 3) w (encodeRow g).p hw
  have hq := depth_eqBits_of_le (i * stride w + 3 + w) w (encodeRow g).q hw
  simp only [isRow, Expr.depth]
  omega

/-- A finite multiplexer over all candidate gates. `f` builds wires; it cannot see ρ. -/
def atRow (w n m i : Nat) (f : BGate → Expr) : Expr :=
  anyGate n m fun g => .and (isRow w i g) (f g)

theorem eval_atRow (ρ : Nat → Bool) (w n m i : Nat) (f : BGate → Expr) :
    (atRow w n m i f).eval ρ = true ↔
    ∃ g, Candidate n m g ∧ (readRow w i ρ).decode = some g ∧ (f g).eval ρ = true := by
  simp only [atRow, eval_anyGate, Expr.eval, Bool.and_eq_true, eval_isRow]

variable {w n m i d : Nat} {ρ : Nat → Bool} {gs : List BGate} {g : BGate}

theorem depth_atRow {f : BGate → Expr} (hf : ∀ g, (f g).depth ≤ d) :
    (atRow w n m i f).depth ≤ max (height w n m + 3) d + 2 * height w n m + 4 := by
  have hh := height_spec w n m
  have he (g : BGate) : (Expr.and (isRow w i g) (f g)).depth ≤ max (height w n m + 3) d + 1 := by
    have := depth_isRow w n m i g
    have := hf g
    rw [Expr.depth]
    omega
  exact Nat.le_trans (depth_anyGate (n := n) (m := m) (h := height w n m)
    (by omega) (by omega) he) (by omega)

theorem Parsed.eval_atRow (a : Parsed w n m ρ gs) (e : gs[i]? = some g) (f : BGate → Expr) :
    (atRow w n m i f).eval ρ = (f g).eval ρ := by
  have hr := ((decodeNet_iff.mp a.decoded).2 i (row_lt a.decoded e)).trans e
  apply Bool.eq_iff_iff.mpr
  rw [Encoding.eval_atRow]
  constructor
  · rintro ⟨g', _, hg, he⟩
    exact Option.some.inj (hg.symm.trans hr) ▸ he
  · exact fun h => ⟨g, a.bounded i g e, hr, h⟩

theorem parsed_of_rows {f : Nat → BGate → Expr}
    (hf : ∀ i, i < n → (atRow w n m i (f i)).eval ρ = true) :
    ∃ gs, Parsed w n m ρ gs := by
  have h (i : Nat) (hi : i < n) := (eval_atRow ρ w n m i (f i)).mp (hf i hi)
  cases hd : decodeNet w n ρ with
  | none =>
    obtain ⟨i, hi, hm⟩ := decodeNet_eq_none_iff.mp hd
    obtain ⟨g, _, hg, _⟩ := h i hi
    rw [Row.decode_eq_none_iff.mpr hm] at hg
    contradiction
  | some gs =>
    refine ⟨gs, hd, ?_⟩
    intro i g e
    have hi := row_lt hd e
    obtain ⟨a, ha, he, _⟩ := h i hi
    rw [(decodeNet_iff.mp hd).2 _ hi, e] at he
    exact (Option.some.inj he).symm ▸ ha

#print axioms Parsed.eval_atRow
#print axioms parsed_of_rows

end CCV.Encoding
