import CCV.DraftCursor.Uniform
import CCV.DraftCursor.Depth

namespace CCV.DraftCursor
open Replay Generator

variable {m n k r c : Nat} {f g : Gen}

theorem pin_strict (m n : Nat) {i j : Nat} (h : i < j) : pin m n i < pin m n j := by
  let B := (last m n).outer
  have hl : i * Sharing.slots B.height < j * Sharing.slots B.height :=
    Nat.mul_lt_mul_of_pos_right h (Sharing.slots_pos _)
  exact Nat.add_lt_add_left (Nat.add_lt_add_left (Nat.add_lt_add_left
    (Nat.add_lt_add_right (Nat.add_lt_add_left hl B.inputs) _) _) _) _

theorem polynomial (h : plan.Uniform f g k r c) (hnm : n ≤ m) :
    (net m n).size ≤ (m+2)^(12*k) := by
  have hs := h.1.gates (pack m n)
  rw [family_eq] at hs
  rw [Nat.pow_mul]
  exact Nat.le_trans hs (Nat.pow_le_pow_left (pack_poly hnm) k)

theorem machine (h : plan.Uniform f g k r c) (m n : Nat) :
    let z := pack m n
    Implements g (parameter z) (net m n) (k * sizeBits z) (c * sizeBits z) := by
  have hg := h.1.implements (pack m n)
  rw [family_eq] at hg
  exact hg

theorem request (h : plan.Uniform f g k r c) {p : Nat} (hp : p < n*m) :
    let z := pack m n
    let w := k * sizeBits z
    let j := pin m n p
    j < (net m n).size ∧ num (word w p) = p ∧ num (word w j) = j ∧
    Run f.step f.cost (r * sizeBits z) (f.start (parameter z) none (word w p)) (f.stop .inp (word w j)) := by
  have hr := h.2 (pack m n) p
  rw [(unpack m n).2, (unpack m n).1, family_eq] at hr
  exact hr hp

def liveFactor (k r c d : Nat) := (r+k+c)*24 + 4*d
def workFactor (k r c : Nat) := 9 * liveFactor k r c depthFactor + 16

private theorem live_bound {b D t d : Nat} (hb : b ≤ 24*t) (hd : D ≤ d*t) (k r c : Nat) :
    r*b ≤ liveFactor k r c d * t ∧ k*b + c*b + 4*D ≤ liveFactor k r c d * t := by
  have a := Nat.mul_le_mul_left (r+k+c) hb
  rw [← Nat.mul_assoc, Nat.add_mul, Nat.add_mul] at a
  rw [liveFactor, Nat.add_mul, Nat.mul_assoc 4]
  omega

private theorem work_bound {v t : Nat} (ht : 1 ≤ t) : 9*(v*t)+16 ≤ (9*v+16)*t := by
  rw [Nat.add_mul, Nat.mul_assoc]
  omega

theorem short (hnm : n ≤ m) : sizeBits (pack m n) ≤ 24 * (m+2).log2 := by
  have := pack_bits hnm
  have := width_le m
  omega

theorem read (h : plan.Uniform f g k r c) (hnm : n ≤ m) {p : Nat} (hp : p < n*m)
    (xs : List Bool) :
    let z := pack m n
    let w := k * sizeBits z
    let init := Boot.start f g (parameter z) (word w p)
    let j := pin m n p
    ∃ t, Run.iter (Boot.next (parameter z) xs) init t =
      some (.eval (final g (word w j) ((net m n).eval xs j))) ∧
      Boot.workspace (parameter z) xs init t ≤ workFactor k r c * order m := by
  obtain ⟨hj,_,_,hr⟩ := request h hp
  have hl := log_le_order m
  have hb := Nat.le_trans (short hnm) (Nat.mul_le_mul_left _ hl)
  obtain ⟨hf,hg⟩ := live_bound hb (all_depth hj) k r c
  obtain ⟨t,he,_,hw⟩ := Boot.evaluate hr (machine h m n) xs hj hf hg
  exact ⟨t,he,Nat.le_trans hw (work_bound (Nat.le_trans (log_pos m) hl))⟩

/-- Both finite controls and all constants precede the dimensions. The
    machine starts from the flat allocation coordinate p. -/
def Bound (f g : Gen) (k r c u : Nat) : Prop :=
  plan.Uniform f g k r c ∧ ∀ m n, 0 < n → n ≤ m →
    let z := pack m n
    let w := k * sizeBits z
    let C := net m n
    C.inputs = n*m*width m ∧ m ≤ C.inputs ∧ C.inputs ≤ 2*(m*m)*(m+2).log2 ∧
    m*m ≤ recordBits m ∧ recordBits m ≤ 41*(m*m)*(m+2).log2 ∧
    (m*m < Capacity.blocks (m*m)^3 ∧ (Capacity.blocks (m*m)-1)^3 ≤ m*m) ∧
    C.size ≤ (m+2)^(12*k) ∧ C.size ≤ (C.inputs+2)^(12*k) ∧
    (∀ j, j < C.size → C.depth j ≤ depthFactor * order m) ∧
    sizeBits z ≤ 24 * (m+2).log2 ∧
    Implements g (parameter z) C w (c*sizeBits z) ∧
    ∀ p, p < n*m →
      let j := pin m n p
      j < C.size ∧ num (word w p) = p ∧ num (word w j) = j ∧
      Run f.step f.cost (r * sizeBits z) (f.start (parameter z) none (word w p))
        (f.stop .inp (word w j)) ∧
      ∀ xs, let init := Boot.start f g (parameter z) (word w p)
        ∃ t, Run.iter (Boot.next (parameter z) xs) init t =
          some (.eval (final g (word w j) (C.eval xs j))) ∧
          Boot.workspace (parameter z) xs init t ≤ u * order m

theorem bounded : ∃ f g k r c u, Bound f g k r c u := by
  obtain ⟨f,g,k,r,c,h⟩ := plan.uniform
  refine ⟨f,g,k,r,c,workFactor k r c,h,?_⟩
  intro m n hn hnm z w C
  obtain ⟨hm,ht⟩ := ranking_size hn hnm
  obtain ⟨hl,hu⟩ := recordBits_bound m
  have hs := polynomial h hnm
  refine ⟨rfl,hm,ht,hl,hu,Capacity.blocks_spec _,hs,
    Nat.le_trans hs (Nat.pow_le_pow_left (Nat.add_le_add_right hm _) _),
    fun _ => all_depth, short hnm, machine h m n, ?_⟩
  intro p hp j
  obtain ⟨hj,hi,he,hr⟩ := request h hp
  exact ⟨hj,hi,he,hr,read h hnm hp⟩

#print axioms pin_strict
#print axioms polynomial
#print axioms machine
#print axioms request
#print axioms read
#print axioms bounded

end CCV.DraftCursor
