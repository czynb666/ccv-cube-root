import CCV.RowCursor.Stage

namespace CCV.RowCursor
open IndexExpr Registers Replay Sharing MuxCursor TreeCursor Stack

variable {n k z r B : Nat}

namespace Stage
variable (a : Stage n k)

def low (fuel : Expr n) (init : Vec n k) (c b j : Expr n) (r : Nat) :=
  max r (max (Vec.degree init r) ((a.cap + fuel + c + (b+j)).degree r))

def launch (fuel : Expr n) (init : Vec n k) : Path n (Flow n) := fun c b j =>
  let f := pack (join (Vec.vars n) init) fuel c b j
  ⟨a.width + 1, Embed.pad a.width (.lit 1) 0 f, a.act,
    fun r => a.power (a.low fuel init c b j r)⟩

theorem tracks {x : Bank n} {src : Bus} {cut : Nat} {out : Nat → Words.Expr}
    (hx : FitsAt z r x) (fuel : Expr n) (init : Vec n k)
    (ready : ∀ d, r ≤ d → a.Ready z d x src cut out) :
    Path.Tracks z x src cut B (fun p g => p.Gives r z x g)
      (a.rule.run z (a.cap.eval z x) out (fuel.eval z x) (Vec.read init z x))
      (a.launch fuel init) := by
  intro c b j h hc _ _ R hr
  let d := a.low fuel init c b j r
  have hd : r ≤ d := Nat.le_max_left ..
  have hi : Vec.degree init r ≤ d := Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)
  have he := hx.expr (a.cap + fuel + c + (b+j))
    (show (a.cap + fuel + c + (b+j)).degree r ≤ d from
      Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..))
  change a.cap.eval z x + fuel.eval z x + c.eval z x + (b.eval z x + j.eval z x) < (z+2)^d at he
  unfold launch
  dsimp only
  rw [Vec.read_pad, read_pack, read_join, hc]
  exact a.runs (r := d) hr (hx.mono hd) (by omega) (ready d hd) _ _ _ _ _ (by omega) (hx.read init hi)
    (by omega) (by omega)

end Stage

namespace Term
variable {v : Nat}

def extend (σ : Vec n v) : Vec (n+4) (v+1) := Fin.cases (key n) (Vec.comp σ (tail n))

theorem read_extend (σ : Vec n v) (z : Nat) (x : Bank n) (i c b j : Nat) :
    Vec.read (extend σ) z (pack x i c b j) = push i (Vec.read σ z x) := by
  funext u
  cases u using Fin.cases with
  | zero => rfl
  | succ u => exact congrFun (Vec.read_comp σ (tail n) z (pack x i c b j)) u

theorem eval_tail (e : Expr n) (z : Nat) (x : Bank n) (i c b j : Nat) :
    (e.subst (tail n)).eval z (pack x i c b j) = e.eval z x := e.eval_subst _ _ _

/-- Nonrecursive nodes branch at entry. An iterator emits one new stage,
    reusing its registers for the selected continuation after the last hop. -/
def build {v n : Nat} (σ : Vec n v) (inputs full cut : Expr n) : Term v → Path n (Flow n)
  | .lit c => Path.leaf (Branch.flow n) (Twig.leaf (.lit c))
  | .var i => Path.leaf (Branch.flow n) (Twig.readVar inputs full cut (i.subst σ))
  | .not e =>
    let p := e.build σ inputs full cut
    Path.fork (Branch.flow n) .nand p p
  | .and l h => Path.fork (Branch.flow n) .and (l.build σ inputs full cut) (h.build σ inputs full cut)
  | .or l h => Path.fork (Branch.flow n) .or (l.build σ inputs full cut) (h.build σ inputs full cut)
  | .xor l h => Path.fork (Branch.flow n) .xor (l.build σ inputs full cut) (h.build σ inputs full cut)
  | .iteLt i j l h => Path.pick (Branch.flow n) (i.subst σ) (j.subst σ)
      (l.build σ inputs full cut) (h.build σ inputs full cut)
  | .iter fuel cap init rule body =>
    let sub := body.build (extend σ) (inputs.subst (tail n)) (full.subst (tail n))
      (cut.subst (tail n)) (cells n) (base n) (pos n)
    Stage.launch ⟨cap.subst σ, rule, sub⟩ (fuel.subst σ) (Vec.comp init σ)

theorem tracks (e : Term v) (σ : Vec n v) (inputs full cut : Expr n) (x : Bank n)
    (hx : FitsAt z r x) (L : Layers) (hi : inputs.eval z x = L.inputs)
    (hf : full.eval z x = slots L.height) (B : Nat) :
    Path.Tracks z x (L.wire L.inputs id) (cut.eval z x) B (fun p g => p.Gives r z x g)
      (e.eval z (Vec.read σ z x)) (e.build σ inputs full cut) := by
  induction e generalizing n r B with
  | lit c => exact Path.Tracks.lit (Branch.flow_sound hx) c
  | var i =>
    rw [eval, build, show i.eval z (Vec.read σ z x) = (i.subst σ).eval z x from
      (i.eval_subst σ z x).symm]
    exact Path.Tracks.leaf (Branch.flow_sound hx) (Twig.tracks_readVar _ _ _ _ z x L hi hf)
  | not e ih =>
    rw [eval, build]
    have ok := ih σ inputs full cut x hx hi hf B
    exact Path.Tracks.fork (Branch.flow_sound hx) rfl ok ok
  | and l h il ir | or l h il ir | xor l h il ir =>
    rw [eval, build]
    exact Path.Tracks.fork (Branch.flow_sound hx) rfl (il σ inputs full cut x hx hi hf B)
      (ir σ inputs full cut x hx hi hf B)
  | iteLt i j l h il ir =>
    have eq (a : Expr _) : a.eval z (Vec.read σ z x) = (a.subst σ).eval z x :=
      (a.eval_subst σ z x).symm
    rw [eval, build, eq i, eq j]
    exact Path.Tracks.pick (Branch.flow_sound hx) _ _ (il σ inputs full cut x hx hi hf B)
      (ir σ inputs full cut x hx hi hf B)
  | iter fuel cap init rule body ih =>
    have eq (a : Expr _) : a.eval z (Vec.read σ z x) = (a.subst σ).eval z x :=
      (a.eval_subst σ z x).symm
    rw [eval, build, eq fuel, eq cap]
    have vi : (fun j => (init j).eval z (Vec.read σ z x)) = Vec.read (Vec.comp init σ) z x :=
      (Vec.read_comp init σ z x).symm
    rw [vi]
    apply Stage.tracks _ hx
    intro d hd i h b j hei hc hj
    let D := max d (rule.bound d)
    have le : d ≤ D := Nat.le_max_left ..
    have lift := Nat.pow_le_pow_right (show 0 < z+2 by omega) le
    let y := pack x i (slots h) b j
    have hy : FitsAt z D y := fits_pack (hx.mono (Nat.le_trans hd le)) hei
      (Nat.lt_of_lt_of_le hc lift) (Nat.lt_of_lt_of_le hj lift)
    have ok := ih (extend σ) (inputs.subst (tail n)) (full.subst (tail n)) (cut.subst (tail n))
      y hy ((eval_tail ..).trans hi) ((eval_tail ..).trans hf) ((z+2)^d)
    unfold y at ok
    rw [read_extend, eval_tail] at ok
    exact ok (cells _) (base _) (pos _) h rfl hc hj

#print axioms tracks
end Term
end CCV.RowCursor
