import CCV.FullGraph.Roots
import CCV.NamedCursor.BootCost
import CCV.Generator.Drive

namespace CCV.FullGraph.Packet
open Replay Generator IndexExpr
open MixedRoots (Root scale)
open NamedCursor.Bootstrap (exponent width work overhead startup implements work_add)

variable {m P k e c d : Nat}

/-- For a given layered graph, one finite control converts a logical
    request to a root and another serves the gate and predecessor queries. -/
structure RunsAt (f g : Gen) (z W r s D B : Nat) (C : Dag) (j q : Nat) : Prop where
  machine : Implements g (parameter z) C W s
  valid : j < C.size
  decodes : num (word W q) = q ∧ num (word W j) = j
  address : Run f.step f.cost r (f.start (parameter z) none (word W q)) (f.stop .inp (word W j))
  trace : ∀ xs : List Bool,
    let init := Boot.start f g (parameter z) (word W q)
    ∃ t, Run.iter (Boot.next (parameter z) xs) init t = some (.eval (final g (word W j) (C.eval xs j))) ∧
      Run.peak (Boot.next (parameter z) xs) Boot.live init t ≤ max r (W+s+4*D) ∧
      Boot.workspace (parameter z) xs init t ≤ B

private theorem start {z j q r D : Nat} {C : Dag} (a : MuxCursor.Code) (addr : Expr 1)
    (hs : C.size ≤ (z+2)^r) (hx : C.inputs ≤ (z+2)^r)
    (hg : ∀ i, i < C.size → a.Spec z i (C.gate i)) (hq : q < (z+2)^r)
    (he : addr.eval z (arg q) = j) (hj : j < C.size) (hd : C.depth j ≤ D) :
    let W := width a addr r z
    RunsAt addr.pin.gen a.gen z W (addr.pin.regs*W+1) (a.body.regs*W+1) D
      (overhead a addr r * sizeBits z + 36*D) C j q := by
  intro W
  have h := implements a addr r hs hx hg
  obtain ⟨fi,fj,hf,_⟩ := startup a addr r hq he
  refine ⟨h,hj,⟨num_word fi,num_word fj⟩,hf,?_⟩
  intro xs
  obtain ⟨t,ht,hp,hw⟩ := Boot.evaluate (B := work a addr r z D) hf h xs hj
    (Nat.le_max_left ..) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4 hd) _) (Nat.le_max_right ..))
  exact ⟨t,ht,hp,Nat.le_trans hw (work_add a addr r z D)⟩

def wordFactor (e d : Nat) := exponent (program e d) (selector e d) (rank e d)
def extra (e d : Nat) := overhead (program e d) (selector e d) (rank e d)
def addressGen (e d : Nat) := (selector e d).pin.gen
def gateGen (e d : Nat) := (program e d).gen

theorem runs (hn : 3 ≤ k+1) (hb : Budget e c) (hd : Depth c d) (m : Nat) (q : Root P (k+1)) :
    let z := pack m P k
    let W := wordFactor e d * sizeBits z
    let D := d * order m P (k+1)
    RunsAt (addressGen e d) (gateGen e d) z W ((selector e d).pin.regs*W+1)
      ((program e d).body.regs*W+1) D (extra e d * sizeBits z + 36*D)
      (net hn e d m P) (q.locate (pins hn e d m P)) (request q) := by
  have hj := (visible hn hb hd m q).1
  exact start (D := d * order m P (k+1)) (program e d) (selector e d) (net_bound hn e d m P)
    (input_bound hn e d m P) (fun _ hi => gate hn hb d hi) (request_fit e d m q)
    (selector_eq hn e d m q) hj (BooleanGraph.bounded_depth _ hj)

namespace RunsAt
variable {f g : Gen} {z W r s D B j q : Nat} {C : Dag}

theorem mono (h : RunsAt f g z W r s D B C j q) {D' B' : Nat} (hd : D ≤ D') (hb : B ≤ B') :
    RunsAt f g z W r s D' B' C j q := by
  refine ⟨h.machine,h.valid,h.decodes,h.address,?_⟩
  intro xs
  obtain ⟨t,ht,hp,hw⟩ := h.trace xs
  exact ⟨t,ht,Nat.le_trans hp (by omega),Nat.le_trans hw hb⟩

theorem run (h : RunsAt f g z W r s D B C j q) (xs : List Bool) :
    Run (Boot.next (parameter z) xs) Boot.live (max r (W+s+4*D))
      (Boot.start f g (parameter z) (word W q)) (.eval (final g (word W j) (C.eval xs j))) := by
  obtain ⟨t,ht,hp,_⟩ := h.trace xs
  exact Run.of_iter ht hp

/-- Only the well-foundedness proof is erased. `Boot.solve` follows the
    transition function without a time bound or the source DAG as input. -/
def bit (h : RunsAt f g z W r s D B C j q) (xs : List Bool) :=
  Boot.solve f g (parameter z) xs (word W q) (Boot.accessible (h.run xs) rfl)

theorem bit_eq (h : RunsAt f g z W r s D B C j q) (xs : List Bool) :
    h.bit xs = some (C.eval xs j) := Boot.solve_eq (h.run xs)

end RunsAt

def answer (hn : 3 ≤ k+1) (hb : Budget e c) (hd : Depth c d) (m : Nat) (q : Root P (k+1))
    (xs : List Bool) : Option Bool :=
  if xs.length = MixedInput.inputs m P (k+1) ∧
      (runs hn hb hd m (.flag (P := P))).bit xs = some true then (runs hn hb hd m q).bit xs else none

private theorem combine {l n : Nat} (hl : l = n) (f x : Bool) :
    (if l = n ∧ some f = some true then some x else none) = some true ↔ (f && x) = true := by
  cases f <;> cases x <;> simp [hl]

theorem answer_iff (hn : 3 ≤ k+1) (hb : Budget e c) (hd : Depth c d)
    (b : Encoding.Extra.Mixed.Data m P (k+1)) (q : Root P (k+1)) :
    answer hn hb hd m q (List.ofFn b.bits) = some true ↔
      ∃ s, Encoding.Extra.Mixed.execute b = some s ∧ q.Matches s := by
  rw [answer,RunsAt.bit_eq,RunsAt.bit_eq]
  have hl : (List.ofFn b.bits).length = MixedInput.inputs m P (k+1) := List.length_ofFn
  rw [combine hl,Root.locate]
  exact correct hn hb hd b q

#print axioms runs
#print axioms RunsAt.bit_eq
#print axioms answer_iff

end CCV.FullGraph.Packet
