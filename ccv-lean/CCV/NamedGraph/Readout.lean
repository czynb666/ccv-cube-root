import CCV.NamedGraph.Front

namespace CCV.NamedGraph
open Encoding Encoding.Extra Encoding.Extra.Named Words Replay

variable {m w n s i : Nat} {b : Data m w n} {d : Task m w n}

def pick (q : Nat) := anyTree q fun j => .and (.var j) (.var (q+j))
def lastDag (q : Nat) := Circuit.dag (q+q) (q.log2+2) [pick q]
def lastPin (q : Nat) := Circuit.address (q+q) (q.log2+2) 0

theorem last_spec (q : Nat) (ys : List Bool) (hy : ys.length ≤ q+q) :
    lastPin q < (lastDag q).size ∧ (lastDag q).depth (lastPin q) ≤ q.log2+2+1 ∧
      ((lastDag q).eval ys (lastPin q) = true ↔
        ∃ j, j < q ∧ codeInput ys j = true ∧ codeInput ys (q+j) = true) := by
  have hd (e : Expr) (he : e ∈ [pick q]) : e.depth ≤ q.log2+2 := by
    have h := depth_anyTree (n := q) (d := 1) (f := fun j => .and (.var j) (.var (q+j)))
      (fun _ _ => Nat.le_refl _)
    rw [List.mem_singleton.mp he, pick]
    exact Nat.le_trans h (by omega)
  obtain ⟨hi,hu,hv⟩ := Circuit.output_spec hd (i := 0) (e := pick q) rfl hy
  refine ⟨hi,hu,?_⟩
  unfold lastDag lastPin
  rw [hv, pick, eval_anyTree]
  simp only [Expr.eval, Bool.and_eq_true]

def feed (m w n s i : Nat) :=
  if i < channels w n then mask m w n i else value m w n s (i - channels w n)

def raw (m w n s : Nat) := splice (body m w n s) (lastDag (channels w n)) (feed m w n s)
def rawPin (m w n s : Nat) := (body m w n s).size + lastPin (channels w n)
def limit (m w n s : Nat) := bodyD m w n s + 1 + ((channels w n).log2+2+1)

private theorem feed_bound (b : Data m w n) (s : Nat) (hi : i < channels w n + channels w n) :
    feed m w n s i < (body m w n s).size ∧
      (body m w n s).depth (feed m w n s i) ≤ bodyD m w n s := by
  rw [feed]
  split
  next h =>
    have hp := front_spec b s (i := dataLen m w n+1+i) (by unfold lanes; omega)
    unfold body mask bodyD
    rw [old_depth _ _ hp.1]
    exact ⟨Nat.lt_of_lt_of_le hp.1 (Nat.le_add_right _ _),Nat.le_trans hp.2.1 (by omega)⟩
  next h =>
    have hp := body_value b s (i := i - channels w n) (by omega)
    exact ⟨hp.1,hp.2.1⟩

theorem raw_spec (b : Data m w n) (s : Nat) :
    let a := raw m w n s
    let xs := List.ofFn b.bits
    let y := (body m w n s).eval xs
    rawPin m w n s < a.size ∧ a.depth (rawPin m w n s) ≤ limit m w n s ∧
      (a.eval xs (rawPin m w n s) = true ↔ ∃ i, i < channels w n ∧
        y (mask m w n i) = true ∧ y (value m w n s i) = true) := by
  intro a xs y
  let q := channels w n
  let ys := List.ofFn fun j : Fin (q+q) => y (feed m w n s j.val)
  have he (j : Nat) (hj : j < q+q) : codeInput ys j = y (feed m w n s j) := by
    simp [codeInput,ys,hj]
  obtain ⟨hi,hd,hv⟩ := last_spec q ys (Nat.le_of_eq List.length_ofFn)
  have hh := splice_spec (a := body m w n s) (b := lastDag q) (pins := feed m w n s)
    (k := bodyD m w n s) xs ys (by
      intro j hj
      have hp := feed_bound b s (i := j) hj
      exact ⟨hp.1,hp.2,(he j hj).symm⟩) hi
  refine ⟨Nat.add_lt_add_left hi _,Nat.le_trans hh.1 (Nat.add_le_add_left hd _),?_⟩
  refine (Iff.trans (show a.eval xs (rawPin m w n s) = true ↔
      (lastDag q).eval ys (lastPin q) = true from Iff.of_eq (congrArg (· = true) hh.2)) hv).trans ?_
  apply exists_congr
  intro i
  refine and_congr_right fun h => ?_
  change i < q at h
  rw [he i (by omega), he (q+i) (by omega)]
  simp only [feed, show channels w n = q from rfl, h, ite_true,
    Nat.not_lt.mpr (Nat.le_add_right q i), ite_false, Nat.add_sub_cancel_left]

theorem raw_value (h : decode s b = some d) :
    (raw m w n s).eval (List.ofFn b.bits) (rawPin m w n s) = d.state b.input d.time.val d.wire := by
  let p := d.loc d.time.val d.wire
  have hp : p < channels w n := loc_bound d _ _
  have he := (body_value b s hp).2.2.trans (port_eval h d.time.val d.wire)
  have hr := (decode_iff.mp h).1
  apply Bool.eq_iff_iff.mpr
  rw [(raw_spec b s).2.2]
  constructor
  · rintro ⟨i,hi,hm,hv⟩
    have eq : p = i := (body_mask hr s hi).2.2.mp hm
    subst i
    exact he.symm.trans hv
  · intro hv
    exact ⟨p,hp,(body_mask hr s hp).2.2.mpr rfl,he.trans hv⟩

def net (m w n s : Nat) := BooleanGraph.bounded (raw m w n s) (limit m w n s)
def flag (m w n s : Nat) := BooleanGraph.pin (raw m w n s) (limit m w n s) (ok m w n)
def result (m w n s : Nat) := BooleanGraph.pin (raw m w n s) (limit m w n s) (rawPin m w n s)

theorem flag_spec (b : Data m w n) (s : Nat) :
    flag m w n s < (net m w n s).size ∧
      ((net m w n s).eval (List.ofFn b.bits) (flag m w n s) = true ↔ ∃ d, decode s b = some d) := by
  obtain ⟨hp,hd,hv⟩ := body_ok b s
  have hi : ok m w n < (raw m w n s).size := Nat.lt_of_lt_of_le hp (Nat.le_add_right _ _)
  have he : (raw m w n s).depth (ok m w n) ≤ limit m w n s := by
    rw [raw, old_depth _ _ hp, limit]; omega
  have f := BooleanGraph.pin_spec _ hi he
  refine ⟨f.1,?_⟩
  unfold net flag
  rw [f.2, raw, old_eval _ _ _ hp, hv]

theorem result_spec (b : Data m w n) (s : Nat) :
    result m w n s < (net m w n s).size ∧ ∀ d, decode s b = some d →
      (net m w n s).eval (List.ofFn b.bits) (result m w n s) = d.state b.input d.time.val d.wire := by
  obtain ⟨hi,hd,_⟩ := raw_spec b s
  have f := BooleanGraph.pin_spec _ hi hd
  exact ⟨f.1,fun _ h => (f.2 _).trans (raw_value h)⟩

/-- Both the address and the request reside on the one read-only input. -/
def solve (m w n s : Nat) (xs : List Bool) : Option Bool :=
  let y := (net m w n s).eval xs
  if xs.length = tape m w n ∧ y (flag m w n s) = true then some (y (result m w n s)) else none

theorem solve_iff (m w n s : Nat) (xs : List Bool) (v : Bool) :
    solve m w n s xs = some v ↔ ∃ (b : Data m w n) (d : Task m w n),
      xs = List.ofFn b.bits ∧ Reads b d ∧ Model.Named.count d.steps ≤ s ∧
      d.state b.input d.time.val d.wire = v := by
  constructor
  · intro h
    unfold solve at h
    dsimp only at h
    split at h
    next hx =>
      have someTape : (Tape.fromList m (size m w n) (2+w+n+n) xs).isSome := by
        rw [Option.isSome_iff_ne_none, Ne, Tape.fromList_none]
        exact fun e => e hx.1
      obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp someTape
      obtain rfl := Tape.fromList_iff.mp hb
      obtain ⟨d,hd⟩ := (flag_spec b s).2.mp hx.2
      obtain ⟨hr,hc⟩ := decode_iff.mp hd
      exact ⟨b,d,rfl,hr,hc,((result_spec b s).2 d hd).symm.trans (Option.some.inj h)⟩
    next => contradiction
  · rintro ⟨b,d,rfl,hr,hc,rfl⟩
    have hd := decode_iff.mpr ⟨hr,hc⟩
    rw [solve, ite_eq_left ⟨List.length_ofFn,(flag_spec b s).2.mpr ⟨d,hd⟩⟩, (result_spec b s).2 d hd]

theorem solve_eq (m w n s : Nat) (xs : List Bool) :
    solve m w n s xs = BooleanInput.OrderedPairs.value m w n s xs := by
  apply Option.ext
  intro v
  exact (solve_iff _ _ _ _ _ v).trans (BooleanInput.OrderedPairs.value_iff _ _ _ _ _ v).symm

#print axioms flag_spec
#print axioms result_spec
#print axioms solve_iff
#print axioms solve_eq

end CCV.NamedGraph
