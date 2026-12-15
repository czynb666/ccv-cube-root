import CCV.Sharing.DivDepth
import CCV.Sharing.DivWiring
import CCV.Sharing.Backend

namespace CCV.Sharing
open Words Words.Bits Replay

/-- A read from an existing DAG, independent of the symbolic word language. -/
def DivBus (D : Dag) (w d : Nat) (a : Bus) : Prop :=
  ∀ i, i < w → a i < D.size ∧ D.depth (a i) ≤ d

variable {D : Dag} {xs : List Bool} {W d H s k : Nat} {ax ay : Bus}

theorem DivBus.rep (h : DivBus D W d ax) (xs : List Bool) :
    Rep (dagTrace D xs) (D.eval xs) D.size d W ax (fun i => .var (ax i)) :=
  fun i hi => ⟨(h i hi).1, rfl, (h i hi).2⟩

structure DivResult (D : Dag) (xs : List Bool) (p : Build Bus) (n w depth value : Nat) : Prop where
  size : (compile D p).size = D.size + n
  safe : Safe D.size (p D.size)
  gate : ∀ i, i < n → (compile D p).gate (D.size + i) = (p D.size).gate i
  out : DivBus (compile D p) w depth (p D.size).out
  eq : busValue (compile D p) xs w (p D.size).out = value

private theorem readResult {p : Build Bus} {n w depth value : Nat} {y : Word}
    (h : Spec (dagTrace (compile D p) xs) D.size p n
      (fun a => Rep (dagTrace (compile D p) xs) (D.eval xs) (D.size+n) depth w a y))
    (he : val (D.eval xs) w y = value) : DivResult D xs p n w depth value := by
  obtain ⟨hs, safe, gate, hr⟩ := compile_spec (d := D) (x := xs) h
  refine ⟨hs, safe, gate, ?_, hr.busValue_eq.trans he⟩
  exact fun i hi => ⟨Nat.lt_of_lt_of_le (hr i hi).lt (Nat.le_of_eq hs.symm), (hr i hi).depth⟩

theorem compile_ladderB {z : Bus} {m : Nat} (hz : DivBus D (divBits W) d z)
    (ht : 2*divBits W ≤ 2^H) (he : busValue D xs (divBits W) z = 2^s - m)
    (hm : 0 < m) (hmu : m ≤ 2^s) (hs : s ≤ W) (hk : 2^k ≤ 2*W) :
    let p := ladderB H (divBits W) s z k
    let C := compile D p
    let a := (p D.size).out
    C.size = D.size + ladderN H (divBits W) k ∧ Safe D.size (p D.size) ∧
    DivBus C (divBits W) (d + ladderD H k) a.1 ∧ DivBus C (divBits W) (d + ladderD H k) a.2 ∧
    busValue C xs (divBits W) a.1 = (2^s-m)^(2^k) ∧
    busValue C xs (divBits W) a.2 = geom (2^s) (2^s-m) (2^k) := by
  let p := ladderB H (divBits W) s z k
  have h := ladderB_spec H s k ((hz.rep xs).extend (p D.size))
  obtain ⟨hn, safe, _, hp, hg⟩ := compile_spec (d := D) (p := p) (x := xs) h
  obtain ⟨ep, eg⟩ := ladder_val (D.eval xs) (z := fun i => .var (z i)) ht he hm hmu hs hk
  refine ⟨hn, safe, ?_, ?_, hp.busValue_eq.trans ep, hg.busValue_eq.trans eg⟩
  · exact fun i hi => ⟨Nat.lt_of_lt_of_le (hp i hi).lt (Nat.le_of_eq hn.symm), (hp i hi).depth⟩
  · exact fun i hi => ⟨Nat.lt_of_lt_of_le (hg i hi).lt (Nat.le_of_eq hn.symm), (hg i hi).depth⟩

theorem compile_approxB (hx : DivBus D (divBits W) d ax) (hy : DivBus D (divBits W) d ay)
    (ht : 2*divBits W ≤ 2^H) (ha : busValue D xs (divBits W) ax < 2^W)
    (hb : 0 < busValue D xs (divBits W) ay) (hbu : busValue D xs (divBits W) ay ≤ 2^s)
    (hs : s ≤ W) (hk : 2^k ≤ 2*W) :
    DivResult D xs (approxB H (divBits W) s k ax ay) (approxN H (divBits W) k) (divBits W)
      (d+approxD H k) (geomApprox (busValue D xs (divBits W) ax) (busValue D xs (divBits W) ay) s (2^k)) := by
  let r := approxB H (divBits W) s k ax ay D.size
  apply readResult (approxB_spec H s k ((hx.rep xs).extend r) ((hy.rep xs).extend r))
  exact approx_val _ ht ha hb hbu hs hk

theorem compile_fixedB (hx : DivBus D (divBits W) d ax) (hy : DivBus D (divBits W) d ay)
    (ht : 2*divBits W ≤ 2^H) (ha : busValue D xs (divBits W) ax < 2^W)
    (hb : 0 < busValue D xs (divBits W) ay) (hbu : busValue D xs (divBits W) ay ≤ 2^s)
    (hub : 2^s ≤ 2 * busValue D xs (divBits W) ay) (hs : s ≤ W)
    (hk : W < 2^k) (hk' : 2^k ≤ 2*W) :
    DivResult D xs (fixedB H (divBits W) s k ax ay) (fixedN H (divBits W) k) (divBits W)
      (d+fixedD H k) (busValue D xs (divBits W) ax / busValue D xs (divBits W) ay) := by
  let r := fixedB H (divBits W) s k ax ay D.size
  apply readResult (fixedB_spec H s k ((hx.rep xs).extend r) ((hy.rep xs).extend r))
  exact fixed_floor _ ht ha hb hbu hub hs hk hk'

theorem compile_divideB (hx : DivBus D W d ax) (hy : DivBus D W d ay)
    (hb : 0 < busValue D xs W ay) :
    DivResult D xs (divideB W ax ay) (divideN W) W (d+divideD W)
      (busValue D xs W ax / busValue D xs W ay) := by
  let r := divideB W ax ay D.size
  apply readResult (divideB_spec ((hx.rep xs).extend r) ((hy.rep xs).extend r))
  exact divide_val _ _ hb

theorem compile_nearestB (hx : DivBus D W d ax) (hy : DivBus D W d ay)
    (hb : 0 < busValue D xs W ay) :
    DivResult D xs (nearestB W ax ay) (nearestN W) W (d+nearestD W)
      (roundNat (busValue D xs W ax) (busValue D xs W ay) (busValue D xs W ax / busValue D xs W ay)) := by
  let r := nearestB W ax ay D.size
  apply readResult (nearestB_spec ((hx.rep xs).extend r) ((hy.rep xs).extend r))
  exact nearest_val _ _ hb

theorem compile_nearestB_optimal (hx : DivBus D W d ax) (hy : DivBus D W d ay)
    (hb : 0 < busValue D xs W ay) (m : Nat) :
    let p := nearestB W ax ay
    let q := busValue (compile D p) xs W (p D.size).out
    let err := fun i : Nat => ((busValue D xs W ax : Int) - (i : Int) * (busValue D xs W ay : Int)).natAbs
    err q ≤ err m ∧ (err q = err m → m ≤ q) := by
  dsimp only
  rw [(compile_nearestB hx hy hb).eq]
  exact roundNat_optimal hb rfl m

#print axioms compile_ladderB
#print axioms compile_approxB
#print axioms compile_fixedB
#print axioms compile_divideB
#print axioms compile_nearestB
#print axioms compile_nearestB_optimal

end CCV.Sharing
