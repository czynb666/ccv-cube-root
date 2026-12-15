import CCV.NamedCursor.Table

namespace CCV.NamedCursor.Engine
open Encoding.Counter IndexExpr
open VM (Tracks)

abbrev Pair := (E → Wire) × (E → Wire)

def save (a b c : E → Wire) : Pair :=
  (fun i => fork .xor (fork .xor (a i) (b i)) (c i), fun i =>
    let k := i-1
    branch i 1 (lit false) (fork .or (fork .and (a k) (b k))
      (fork .and (fork .xor (a k) (b k)) (c k))))

def merge (a b : Pair) :=
  let mid := save a.1 a.2 b.1
  save mid.1 mid.2 b.2

def ct {α : Type} [OfNat α 0] [OfNat α 4] (r i n off d t : α) : Args α := ⟨4,r,i,0,n,off,d,t⟩

def counter (r n off d : E) : Pair :=
  (fun i => jump (ct r i n off d 0), fun i => jump (ct r i n off d 1))

def countBody (G : E → E → Wire) (p : Args E) : Wire :=
  let d := p.w/2
  let l := Expr.iteLt p.u d p.u d
  let v := merge (counter p.kind l p.v d) (counter p.kind (p.u-l) (p.v+l) d)
  branch p.w 2
    (branch p.t 1 (branch p.a 1 (branch p.u 1 (lit false) (G p.kind p.v)) (lit false)) (lit false))
    (branch p.t 1 (v.1 p.a) (v.2 p.a))

namespace Context
variable (C : Context) (x : X)

def WordAt (a : Words.Word) (p : E → Wire) := ∀ i : E, i.eval C.vm.z x < C.B →
  C.vm.Tracks x (a (i.eval C.vm.z x)) (p i)
def PairAt (a : Encoding.Counter.Pair) (p : Pair) := C.WordAt x a.1 p.1 ∧ C.WordAt x a.2 p.2

variable {C x} {a b c : Words.Word} {u v w : E → Wire}

theorem save_at (ha : C.WordAt x a u) (hb : C.WordAt x b v) (hc : C.WordAt x c w) :
    C.PairAt x (Encoding.Counter.save a b c) (Engine.save u v w) := by
  constructor
  · intro i hi; exact Tracks.xor (Tracks.xor (ha i hi) (hb i hi)) (hc i hi)
  · intro i hi
    unfold Engine.save Encoding.Counter.save
    cases e : i.eval C.vm.z x with
    | zero => exact Tracks.left (by rw [e]; exact Nat.zero_lt_one) (Tracks.lit false)
    | succ j =>
      have ee : (i-1).eval C.vm.z x = j := congrArg (· - 1) e
      have lt : (i-1).eval C.vm.z x < C.B := by omega
      have p := ha _ lt
      have q := hb _ lt
      have r := hc _ lt
      rw [ee] at p q r
      exact Tracks.right (by rw [e]; exact Nat.not_lt.mpr (Nat.succ_pos _))
        (Tracks.or (Tracks.and p q) (Tracks.and (Tracks.xor p q) r))

theorem merge_at {a b : Encoding.Counter.Pair} {u v : Pair}
    (ha : C.PairAt x a u) (hb : C.PairAt x b v) : C.PairAt x (Encoding.Counter.merge a b) (Engine.merge u v) := by
  have h := save_at ha.1 ha.2 hb.1
  exact save_at h.1 h.2 hb.2

variable {G : E → E → Wire} {r n : Nat} {f : Nat → Words.Expr}

def CountOK (C : Context) (r h n off : Nat) (f : Nat → Words.Expr) :=
  ∀ i, i < C.B →
    C.vm.Calls (ct r i n off (2^h) 0) ((tree h n (fun j => f (off+j))).1 i) ∧
    C.vm.Calls (ct r i n off (2^h) 1) ((tree h n (fun j => f (off+j))).2 i)

theorem CountOK.at_pair {h off : Nat} (ok : C.CountOK r h n off f) {k u v d : E}
    (hk : k.eval C.vm.z x = r) (hu : u.eval C.vm.z x = n) (hv : v.eval C.vm.z x = off)
    (hd : d.eval C.vm.z x = 2^h) :
    C.PairAt x (tree h n (fun j => f (off+j))) (counter k u v d) := by
  constructor <;> intro i hi <;> apply Tracks.jump <;> simp only [ct, eval, hk, hu, hv, hd]
  · exact (ok _ hi).1
  · exact (ok _ hi).2

theorem count_tree (ready : C.vm.Offers 4 (countBody G fields)) (hr : r < C.vm.cap)
    (leaf : ∀ (x : X) (q j : E), q.eval C.vm.z x = r → j.eval C.vm.z x < C.B →
      C.vm.Tracks x (f (j.eval C.vm.z x)) (G q j))
    (h n off : Nat) (hh : 2^h ≤ C.B) (hs : off+n ≤ C.B) : C.CountOK r h n off f := by
  have bd := C.bounds
  induction h generalizing n off with
  | zero =>
    intro i hi
    rw [tree]
    constructor <;> apply VM.enter ready rfl (by unfold Args.Small; dsimp only [ct]; omega) <;>
      intro c b j <;> unfold countBody <;> refine Tracks.left (Nat.lt_succ_self 1) ?_
    · refine Tracks.left Nat.zero_lt_one ?_
      cases i with
      | succ i => exact Tracks.right (Nat.not_lt.mpr (Nat.succ_pos _)) (Tracks.lit false)
      | zero =>
        refine Tracks.left Nat.zero_lt_one ?_
        split
        · next hn => exact Tracks.left (show n < 1 by omega) (Tracks.lit false)
        · next hn =>
          refine Tracks.right (show ¬ n < 1 by omega) ?_
          exact leaf _ _ _ rfl (show off < C.B by omega)
    · exact Tracks.right (Nat.lt_irrefl 1) (Tracks.lit false)
  | succ h ih =>
    let l := min n (2^h)
    have hd : 2^(h+1)/2 = 2^h := by rw [Nat.pow_succ]; omega
    have big : ¬ 2^(h+1) < 2 := by rw [Nat.pow_succ]; have := Nat.two_pow_pos h; omega
    have lt : 2^h ≤ C.B := by rw [Nat.pow_succ] at hh; omega
    have left := ih l off lt (by unfold l; omega)
    have right := ih (n-l) (off+l) lt (by unfold l; omega)
    intro i hi
    rw [tree]
    simp only [← Nat.add_assoc off]
    have pair (t c b j : Nat) :
        let x := frame (ct r i n off (2^(h+1)) t) c b j
        let d := fields.w / 2
        let u := Expr.iteLt fields.u d fields.u d
        C.PairAt x (Encoding.Counter.merge (tree h l (fun j => f (off+j)))
          (tree h (n-l) (fun j => f (off+l+j))))
          (Engine.merge (counter fields.kind u fields.v d)
            (counter fields.kind (fields.u-u) (fields.v+u) d)) := by
      intro x d u
      have he : u.eval C.vm.z x = l := by
        change (if n < 2^(h+1)/2 then n else 2^(h+1)/2) = min n (2^h)
        rw [hd]; split <;> omega
      exact merge_at (left.at_pair rfl he rfl hd)
        (right.at_pair rfl (congrArg (n - ·) he) (congrArg (off + ·) he) hd)
    constructor <;> apply VM.enter ready rfl (by unfold Args.Small; dsimp only [ct]; omega) <;>
      intro c b j <;> unfold countBody <;> refine Tracks.right big ?_
    · exact Tracks.left Nat.zero_lt_one ((pair 0 c b j).1 fields.a hi)
    · exact Tracks.right (Nat.lt_irrefl 1) ((pair 1 c b j).2 fields.a hi)

#print axioms merge_at
#print axioms count_tree

end Context
end CCV.NamedCursor.Engine
