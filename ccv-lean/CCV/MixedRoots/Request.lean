import CCV.MixedGraph.Layered
import CCV.Sharing.Address

namespace CCV.MixedRoots

variable {m P N k : Nat}

/-- A port is always in range, including the empty table where only the
    acceptance flag can be requested. -/
inductive Root (P N : Nat) where
  | flag
  | kind (i : Fin (2*P)) (t : Option Model.Kind)
  | value (i : Fin (2*P)) (x : Option (Model.Val N))

def Root.locate (a : MixedOut.Archive N) : Root P N → Nat
  | .flag => a.flag
  | .kind i t => (a.row i).kind t
  | .value i x => (a.row i).value x

inductive Request (P N : Nat) where
  | output (q : Root P N)
  | size

def Request.answer (hn : 3 ≤ k+1) (m : Nat) : Request P (k+1) → Nat
  | .output q => q.locate (MixedGraph.outputs hn m P)
  | .size => (MixedGraph.graph hn m P).size

def kindNo : Option Model.Kind → Nat
  | none => 0
  | some .bit => 1
  | some .plane => 2

/-- Dense logical payload alphabet. These are not the column numbers
    of the physical decoder: the kind and value alphabets both start at 0. -/
def valueNo : Option (Model.Val N) → Nat
  | none => 0
  | some (.bit false) => 1
  | some (.bit true) => 2
  | some (.plane .bot) => 3
  | some (.plane .top) => 4
  | some (.plane (.atom j)) => j.val + 5

def Request.tag : Request P N → Nat
  | .output .flag => 0
  | .output (.kind ..) => 1
  | .output (.value ..) => 2
  | .size => 3

def Request.row : Request P N → Nat
  | .output (.kind i _) | .output (.value i _) => i.val
  | _ => 0

def Request.symbol : Request P N → Nat
  | .output (.kind _ t) => kindNo t
  | .output (.value _ x) => valueNo x
  | _ => 0

theorem kindNo_lt (t : Option Model.Kind) : kindNo t < 3 := by
  rcases t with _ | (_ | _) <;> decide

theorem valueNo_lt (x : Option (Model.Val N)) : valueNo x < N+5 := by
  rcases x with _ | ((_ | _) | (_ | j | _)) <;> simp only [valueNo] <;> omega

def scale (m P N : Nat) := max (P+N) (MixedInput.inputs m P N)

def pack (b m P k i x t : Nat) := ((((m*b + P)*b + k)*b + i)*b + x)*4 + t

def Request.code (m : Nat) (q : Request P (k+1)) :=
  pack (scale m P (k+1) + 2) m P k q.row q.symbol q.tag

namespace Request

theorem tag_lt (q : Request P N) : q.tag < 4 := by
  rcases q with (_ | _ | _) | _ <;> simp [tag]

theorem row_le (q : Request P N) : q.row ≤ 2*P := by
  rcases q with (_ | i | i) | _
  · exact Nat.zero_le _
  · exact Nat.le_of_lt i.isLt
  · exact Nat.le_of_lt i.isLt
  · exact Nat.zero_le _

theorem symbol_le (m : Nat) (q : Request P N) : q.symbol ≤ MixedInput.inputs m P N := by
  have h (i : Fin (2*P)) : N+5 ≤ MixedInput.inputs m P N :=
    Nat.le_trans (Nat.le_mul_of_pos_right _ (by have := i.isLt; omega : 0 < P))
      (MixedInput.tape_bound m P N)
  rcases q with (_ | ⟨i,t⟩ | ⟨i,x⟩) | _
  · exact Nat.zero_le _
  · exact Nat.le_trans (by have := kindNo_lt t; change kindNo t ≤ N+5; omega) (h i)
  · exact Nat.le_trans (Nat.le_of_lt (valueNo_lt x)) (h i)
  · exact Nat.zero_le _

theorem digits (m : Nat) (q : Request P (k+1)) :
    let b := scale m P (k+1) + 2
    m < b ∧ P < b ∧ k < b ∧ q.row < b ∧ q.symbol < b := by
  intro b
  have hm : m ≤ MixedInput.inputs m P (k+1) := Nat.le_add_right ..
  have hi := Nat.le_trans (Nat.mul_le_mul_right P (by omega : 2 ≤ k+1+5))
    (MixedInput.tape_bound m P (k+1))
  have hr := q.row_le
  have hs := q.symbol_le m
  unfold b scale
  omega

private theorem append_lt {x b y r : Nat} (hx : x < b^r) (hy : y < b) : x*b+y < b^(r+1) := by
  rw [Nat.pow_succ]
  have h := Nat.mul_le_mul_right b hx
  rw [Nat.succ_mul] at h
  omega

theorem code_lt (m : Nat) (q : Request P (k+1)) :
    q.code m < (scale m P (k+1) + 2)^7 := by
  let b := scale m P (k+1) + 2
  obtain ⟨hm,hP,hk,hi,hx⟩ := q.digits m
  have h1 : m < b^1 := by rw [Nat.pow_one]; exact hm
  have h5 := append_lt (append_lt (append_lt (append_lt h1 hP) hk) hi) hx
  change _ < b^5 at h5
  have h4 : 4 ≤ b^2 := Nat.pow_le_pow_left (by unfold b; omega : 2 ≤ b) 2
  change ((((m*b + P)*b + k)*b + q.row)*b + q.symbol)*4 + q.tag < b^(5+2)
  rw [Nat.pow_add]
  have ht := q.tag_lt
  exact Nat.lt_of_lt_of_le (by omega) (Nat.mul_le_mul_left (b^5) h4)

/-- Inverse of the numerical encoding, independent of the function
    subsequently computed on the six logical fields. -/
theorem unpack (m : Nat) (q : Request P (k+1))
    (f : Nat → Nat → Nat → Nat → Nat → Nat → Nat) :
    let b := scale m P (k+1) + 2
    let i := q.code m
    let a := i / 4
    f (a/b/b/b/b) (a/b/b/b%b) (a/b/b%b) (a/b%b) (a%b) (i%4) = f m P k q.row q.symbol q.tag := by
  intro b i a
  obtain ⟨_,hP,hk,hi,hx⟩ := q.digits m
  let d := m*b + P
  let e := d*b + k
  let u := e*b + q.row
  let v := u*b + q.symbol
  obtain ⟨h1,t⟩ := Sharing.lane_unpack v q.tag_lt
  obtain ⟨h2,x⟩ := Sharing.lane_unpack u hx
  obtain ⟨h3,r⟩ := Sharing.lane_unpack e hi
  obtain ⟨h4,y⟩ := Sharing.lane_unpack d hk
  obtain ⟨h5,p⟩ := Sharing.lane_unpack m hP
  change a = v at h1
  change i%4 = q.tag at t
  change v/b = u at h2
  change v%b = _ at x
  change u/b = e at h3
  change u%b = _ at r
  change e/b = d at h4
  change e%b = _ at y
  change d/b = m at h5
  change d%b = _ at p
  rw [h1,t,h2,x,h3,r,h4,y,h5,p]

#print axioms code_lt
#print axioms unpack

end Request
end CCV.MixedRoots
