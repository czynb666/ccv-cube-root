import CCV.Registers.Cover
import CCV.Registers.Recipes

namespace CCV.Registers.Post

open CCV.Replay

def addr : Fin 6 := 0
def span : Fin 6 := 1
def index : Fin 6 := 2
def origin : Fin 6 := 3
def two : Fin 6 := 4
def tmp : Fin 6 := 5

/-- The original query is never overwritten during descent. `v` is a volume
    in input bits, `u` is a local gate number biased by two row widths,
    and `l` is the bit address of the first leaf of this subtree. -/
def bank (a v u l r : Nat) : Bank 6 := fun i => match i.val with
  | 0 => a
  | 1 => v
  | 2 => u
  | 3 => l
  | 4 => 2
  | _ => r

theorem bank_ext {s t : Bank 6} (ha : s addr = t addr) (hv : s span = t span)
    (hu : s index = t index) (hl : s origin = t origin) (ht : s two = t two)
    (hr : s tmp = t tmp) : s = t := by
  funext i
  have h : i = addr ∨ i = span ∨ i = index ∨ i = origin ∨ i = two ∨ i = tmp := by
    unfold addr span index origin two tmp; omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

def half : Stmt 6 := Recipes.div span tmp (.reg span) (.reg two)

private def right : Stmt 6 :=
  .seq (.sub index (.reg index) (.reg span) false) <|
  .seq (.add index (.reg index) .param false) (.add origin (.reg origin) (.reg span) false)

def shrink : Stmt 6 :=
  .seq half <|
  .seq (.add tmp (.reg span) .param false) <|
  .seq (.branch (.reg index) (.reg tmp) .skip right) (.set tmp .zero)

private def inner (op : Op) : Query 6 :=
  .pre half <|
  .pre (.sub tmp (.reg addr) (.reg span) false) <|
  .pre (.sub addr (.reg addr) .param false) (.bin op tmp addr)

private def outer (op : Op) : Query 6 :=
  .pre (.sub index (.reg index) (.reg span) false) <|
  .pre (.add origin (.reg origin) (.reg index) false) <|
  .pre (.add span (.reg origin) .param false) (.bin op origin span)

def finish (op : Op) : Query 6 := .pre (.add tmp .param .param false)
  (.branch (.reg tmp) (.reg span) (inner op) (outer op))

def visit (op : Op) : Query 6 := .pre (.loop (.reg index) (.reg span) shrink) (finish op)

variable {n w a v u l r : Nat}

private theorem half_runs (a u l r : Nat) (hv : v + v < 2^w) :
    Runs n w half (bank a (v+v) u l r) (bank a v u l 0) := by
  have h := Recipes.div_runs (s := bank a (v+v) u l r) (n := n) (w := w) span tmp
    (.reg span) (.reg two) (by decide) (by intro h; cases h) (by intro h; cases h) hv
  refine h.trans_eq ?_
  exact bank_ext rfl (show (v+v)/2 = v by omega) rfl rfl rfl rfl

private theorem threshold (a u l : Nat) (hv : v + n < 2^w) :
    Runs n w (.add tmp (.reg span) .param false) (bank a v u l 0) (bank a v u l (v+n)) := by
  rw [← show put (bank a v u l 0) tmp (v+n) = bank a v u l (v+n) from
    bank_ext rfl rfl rfl rfl rfl rfl]
  exact .add hv

private theorem clear {s : Bank 6} (e : put s tmp 0 = bank a v u l 0) :
    Runs n w (.set tmp .zero) s (bank a v u l 0) := by
  rw [← e]; exact .add (Nat.two_pow_pos _)

theorem shrink_left (a l : Nat) (hv : v+v < 2^w) (ht : v+n < 2^w) (h : u < v+n) :
    Runs n w shrink (bank a (v+v) u l 0) (bank a v u l 0) :=
  .seq (half_runs a u l 0 hv) (.seq (threshold a u l ht) (.seq (.yes h .skip)
    (clear (bank_ext rfl rfl rfl rfl rfl rfl))))

theorem shrink_right (a : Nat) (hv : v+v < 2^w) (ht : v+n < 2^w) (h : v+n ≤ u)
    (hi : u-v+n < 2^w) (hl : l+v < 2^w) :
    Runs n w shrink (bank a (v+v) u l 0) (bank a v (u-v+n) (l+v) 0) :=
  .seq (half_runs a u l 0 hv) (.seq (threshold a u l ht)
    (.seq (.no h (.seq .sub (.seq (.add hi) (.add hl)))) (clear (bank_ext rfl rfl rfl rfl rfl rfl))))

private theorem twice (a v u l : Nat) (hn : n+n < 2^w) :
    Runs n w (.add tmp .param .param false) (bank a v u l 0) (bank a v u l (n+n)) := by
  rw [← show put (bank a v u l 0) tmp (n+n) = bank a v u l (n+n) from
    bank_ext rfl rfl rfl rfl rfl rfl]
  exact .add hn

theorem finish_inner (op : Op) (a u l : Nat) (hv : v+v < 2^w) (hn : n < v) :
    Yields n w (finish op) (bank a (v+v) u l 0) (.bin op (a-v) (a-n)) :=
  .pre (twice a _ u l (by omega)) (.yes (show n+n < v+v by omega)
    (.pre (half_runs a u l _ hv) (.pre .sub (.pre .sub .bin))))

theorem finish_outer (op : Op) (a : Nat) (hv : n+n < 2^w) (hl : l+(u-(n+n))+n < 2^w) :
    Yields n w (finish op) (bank a (n+n) u l 0)
      (.bin op (l+(u-(n+n))) (l+(u-(n+n))+n)) :=
  .pre (twice a _ u l hv) (.no (Nat.le_refl _) (.pre .sub
    (.pre (.add (show l+(u-(n+n)) < 2^w by omega)) (.pre (.add hl) .bin))))

#print axioms shrink_left
#print axioms shrink_right
#print axioms finish_inner
#print axioms finish_outer

end CCV.Registers.Post
