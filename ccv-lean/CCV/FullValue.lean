import CCV.ValueScan
import CCV.HistoryVerifier.Space

namespace CCV.ValueScan
open Replay Model FullGraph
open FullGraph.Packet (pack target)
open HistoryVerifier (Prog log_mono log_add)
open MixedRoots (Root)
open Encoding.Extra.Mixed (Data execute)

variable {a e d u v l w r s b P m k : Nat} {f g : Gen}

theorem target_log (P N : Nat) : sizeBits (P+N) ≤ target P N := by
  have h := Nat.pow_le_pow_right (show 0 < sizeBits (P+N) from Nat.succ_pos _) (by decide : 1 ≤ 4)
  rw [Nat.pow_one] at h
  exact Nat.le_trans h (Nat.le_mul_of_pos_left _ (Capacity.blocks_pos P))

theorem cost_le (P N b : Nat) :
    let T := target P N
    max (b*T) (1 + cost N (b*T)) ≤ (b+20)*T := by
  intro T
  have hp : 1 ≤ T := Nat.le_trans (Nat.succ_pos _) (target_log P N)
  have hx : sizeBits N ≤ T := Nat.le_trans (log_mono (Nat.le_add_left _ _)) (target_log P N)
  have h1 := log_add N 5
  have h2 := log_add N 6
  have h3 : sizeBits 5 = 3 := by decide
  have h4 : sizeBits 6 = 4 := by decide
  have hb : max (b*T) (1+(sizeBits (N+5)+1)) ≤ b*T + (1+(sizeBits (N+5)+1)) :=
    Nat.max_le.mpr ⟨Nat.le_add_right ..,Nat.le_add_left ..⟩
  rw [Nat.add_mul,cost,show N+5+1 = N+6 from rfl]
  apply Nat.max_le.mpr
  exact ⟨Nat.le_add_right ..,Nat.le_trans
    (Nat.add_le_add_left (Nat.add_le_add_left hb _) _) (by omega)⟩

def program (f g : Gen) (w m : Nat) (i : Fin (2*P)) (xs : List Bool) (k : Nat) :=
  let z := pack m P k
  checked (N := k+1) (call f g z (w * sizeBits z) xs) i

theorem runs (h : MixedUniform.Bound a e d f g u v l w r s b) (hn : 3 ≤ k+1)
    (hm : m ≤ (P+(k+1)+2)^a) (x : Data m P (k+1)) (i : Fin (2*P)) :
    (program f g w m i (List.ofFn x.bits) k).Runs ((b+20)*target P (k+1))
      ((execute x).map fun y => code (y.out i)) := by
  obtain ⟨_,_,_,_,_,_,asks,sem⟩ := h m P k hn hm
  have read := fun q => call_run (List.ofFn x.bits) q (asks q)
  have hs := sem x
  exact (checked_run (ans := fun q => (net hn e d m P).eval (List.ofFn x.bits)
    (q.locate (pins hn e d m P))) read i hs.1 hs.2).mono (cost_le P (k+1) b)

/-- A single measured run retrieves an entire value, including an atom
    index. It never allocates a vector of the individual gate results. -/
theorem whole_value (a : Nat) : ∃ (f g : Gen) (w B : Nat), ∀ m P k, 3 ≤ k+1 → m ≤ (P+(k+1)+2)^a →
    ∀ (x : Data m P (k+1)) (i : Fin (2*P)),
      let p := program f g w m i (List.ofFn x.bits) k
      ∃ t endState, Run.iter p.step p.start t = some endState ∧ p.step endState = none ∧
        p.read endState = some ((execute x).map fun y => code (y.out i)) ∧
        Run.peak p.step p.cost p.start t ≤ B * target P (k+1) ∧
        p.workspace t ≤ B * target P (k+1) := by
  obtain ⟨e,_,d,_,_,f,g,u,v,l,w,r,s,b,h,_⟩ := MixedUniform.mixed a
  refine ⟨f,g,w,32*(b+20+1),?_⟩
  intro m P k hn hm x i
  have hp : 0 < target P (k+1) := Nat.lt_of_lt_of_le (Nat.succ_pos _) (target_log P (k+1))
  exact (runs h hn hm x i).physical (Nat.le_refl _) hp

#print axioms cost_le
#print axioms runs
#print axioms whole_value

end CCV.ValueScan
