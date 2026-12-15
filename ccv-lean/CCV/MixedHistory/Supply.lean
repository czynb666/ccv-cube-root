import CCV.MixedHistory.Boot
import CCV.HistoryVerifier.General

namespace CCV.MixedHistory
open Replay HistoryVerifier Schedule
open Encoding.Extra.Mixed (Data Reads Rows)

def simulation (e d : Nat) (M : Machine) (g : Gen) (x : List Bool) (T p U m P k : Nat) : Instance :=
  ⟨M, g, device e d m P k, x, T, p, U⟩

/-- The original supplier has to halt with the requested bit. No
    totality assumption is imposed on the other candidate strings. -/
def emits (g : Gen) (x y : List Bool) (B : Nat) (a : List Bool) (v : Option Bool) : Prop :=
  let params := x.flatMap (fun b => [true,b]) ++ false :: y
  ∃ b, v = some b ∧ Run g.step g.cost B (g.start params none a) (g.stop (.lit b) [])

/-- The input protocol and the witness are independent of the two Boot
    programs. Each enabled write names an actual bit of the mixed store. -/
def supply (M : Machine) (g : Gen) (x : List Bool) (T p U m P N : Nat) : Prop :=
  let W := sizeBits (T + MixedInput.inputs m P N + 2*P + M.states)
  let A := W + sizeBits (fields M) + sizeBits W + 1
  3 ≤ N ∧ ∃ (y : List Bool) (b : Data m P N) (ds : Rows P N)
      (s : Model.Store (Model.Val N)) (tab : Nat → Raw M W),
    let send := emits g x y (U+A)
    y.length = p ∧
    (∀ i : Fin (MixedInput.inputs m P N), send (false :: word W i.val) (some (b.bits i))) ∧
    Reads b ds ∧ Model.run b.input (List.ofFn ds) = some s ∧
    ∀ t, t ≤ T →
      (∀ (j : Fin (fields M)) (l : Fin W), send (true :: (word W t ++ word (sizeBits (fields M)) j.val ++
        word (sizeBits W) l.val)) (tab t j l)) ∧
      stateNo (tab t) < M.states ∧
      (∀ i, enable (tab t) i = 0 ∨ (enable (tab t) i = 1 ∧
        ∀ l, ∃ v, s.out (address (tab t) i l) = some (.bit v))) ∧
      decode (unpack (tab t) (archive s)) = trueRow M x T t

theorem available {N : Nat} (s : Model.Store (Model.Val N)) (p : Nat) :
    (archive s p).isSome = true ↔ ∃ v, s.out p = some (.bit v) := by
  rw [Option.isSome_iff_exists]
  exact exists_congr (archive_some_iff s p)

private theorem tape_sends {E : Instance} {y : List Bool} {data : E.Data} {v : Fin E.d.L → Bool}
    (hd : ∀ i, E.sends y (E.netAddr i) (data i)) (hx : Instance.tape data = List.ofFn v)
    (i : Fin E.d.L) : E.sends y (E.netAddr i) (some (v i)) := by
  have h := congrArg (fun xs : List Bool => xs[i.val]?) hx
  simp only [Instance.tape, List.getElem?_ofFn, i.isLt, dite_true, Option.some.injEq] at h
  obtain ⟨b,hb,hr⟩ := hd i
  rw [hb] at h
  exact ⟨b,congrArg some h.symm,hr⟩

variable {M : Machine} {g : Gen} {x : List Bool} {T p U m P k e d : Nat}

theorem supply_iff : supply M g x T p U m P (k+1) ↔
    (simulation e d M g x T p U m P k).Promise (legal m P (k+1)) := by
  constructor
  · rintro ⟨hn,y,b,ds,s,tab,hy,hb,hr,hu,ht⟩
    refine ⟨y,hy,fun i => some (b.bits i),tab,archive s,hb,⟨hn,b,ds,s,rfl,hr,hu,rfl⟩,?_⟩
    intro t h
    obtain ⟨hs,hq,he,hv⟩ := ht t h
    refine ⟨hs,hq,?_,hv⟩
    simp only [available]
    exact he
  · rintro ⟨y,hy,data,tab,out,hd,⟨hn,b,ds,s,hb,hr,hu,rfl⟩,ht⟩
    have send := tape_sends (E := simulation e d M g x T p U m P k)
      (data := data) (v := b.bits) hd hb
    refine ⟨hn,y,b,ds,s,tab,hy,send,hr,hu,?_⟩
    intro t h
    obtain ⟨hs,hq,he,hv⟩ := ht t h
    refine ⟨hs,hq,?_,hv⟩
    simp only [available] at he
    exact he

#print axioms available
#print axioms supply_iff

end CCV.MixedHistory
