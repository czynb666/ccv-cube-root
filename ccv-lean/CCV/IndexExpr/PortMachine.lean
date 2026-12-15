import CCV.IndexExpr.Port

namespace CCV.IndexExpr.Port
open Registers Replay Generator RowLayout SeriesDag

/-- One source program for all record widths, input counts, capacities,
    requests and ports. Its only parameter tape is `parameter L`. -/
def machine := selector.pin.gen
def k := selector.pin.exponent 7
def d := selector.pin.regs
def width (L : Nat) := k * sizeBits L
def space (L : Nat) := (d*k + 1) * sizeBits L

variable {w n m cap : Nat} {q : Port}

theorem writes (w m cap : Nat) (h : q.Valid n) :
    Writes (inputs w n m) (width (inputs w n m)) selector.stmt
      (start selector.pin.src (q.request w n m cap)) selector.pin.dst (q.address w n m cap) := by
  have r := selector.writes 7 (Nat.le_refl _) (request_lt w m cap h)
  rwa [eval_selector w m cap h] at r

theorem yields (w m cap : Nat) (h : q.Valid n) :
    Yields (inputs w n m) (width (inputs w n m)) selector.pin.query
      (start selector.pin.src (q.request w n m cap)) (.inp (q.address w n m cap)) := by
  obtain ⟨t, ht, et, _⟩ := writes w m cap h
  rw [← et]
  exact .pre ht .inp

theorem fits (w m cap : Nat) (h : q.Valid n) :
    let L := inputs w n m
    q.request w n m cap < 2^width L ∧ q.address w n m cap < 2^width L := by
  intro L
  have hi := request_lt w m cap h
  have hr : 7 ≤ k := Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)
  have he : selector.degree 7 ≤ k := Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..)
  have ho := (selector.small_of_bound 7 L (arg (q.request w n m cap)) (fun _ => hi)
    (Expr.fit_degree L he)).lt
  rw [eval_selector w m cap h] at ho
  exact ⟨Nat.lt_of_lt_of_le hi (Expr.fit_degree L hr), ho⟩

theorem sends (w m cap : Nat) (h : q.Valid n) :
    let L := inputs w n m
    Address.Sends L (width L) (space L) selector.address (q.request w n m cap) (q.address w n m cap) := by
  intro L
  obtain ⟨t, ht, et, _⟩ := writes w m cap h
  rw [← et]
  exact ht.sends selector.pin.dst (fits w m cap h).1 (param_fits L (show 0 < k from Nat.le_max_left ..))
    (log_budget d k L)

theorem run (w m cap : Nat) (h : q.Valid n) :
    let L := inputs w n m
    Run machine.step machine.cost (space L)
      (machine.start (parameter L) none (word (width L) (q.request w n m cap)))
      (machine.stop .inp (word (width L) (q.address w n m cap))) := by
  intro L
  exact (yields w m cap h).root_run (fits w m cap h).1 (param_fits L (show 0 < k from Nat.le_max_left ..))
    (log_budget d k L)

theorem exact_peak (w m cap : Nat) (h : q.Valid n) :
    let L := inputs w n m
    let init := machine.start (parameter L) none (word (width L) (q.request w n m cap))
    ∃ t, Run.iter machine.step init t = some (machine.stop .inp (word (width L) (q.address w n m cap))) ∧
      Run.peak machine.step machine.cost init t = d * width L + 1 := by
  have r := yields w m cap h
  have p : 0 < k := Nat.le_max_left ..
  exact Yields.exact_peak (p := parameter (inputs w n m)) (j := selector.pin.src)
    (a := selector.pin.query) (g := .inp (q.address w n m cap)) (by rwa [parameter_value])
    (fits w m cap h).1 (by rw [parameter_value]; exact param_fits _ p) none

/-- The address phase is closed. This separate adapter explicitly requires
    the gate generator for the *same* physical graph and word width. -/
theorem boot {g : Gen} {S : Nat} (h : q.Valid n)
    (hg : Implements g (parameter (inputs w n m)) (Encoded.graph w n m cap)
      (width (inputs w n m)) S) (xs : List Bool) :
    let L := inputs w n m
    let C := Encoded.graph w n m cap
    let u := q.address w n m cap
    let D := 4097 * Capacity.blocks cap * (Encoded.depthFactor * sizeBits L^3)
    let B := max (space L) (width L + S + 4*D)
    let init := Boot.start machine g (parameter L) (word (width L) (q.request w n m cap))
    ∃ t, Run.iter (Boot.next (parameter L) xs) init t =
        some (.eval (final g (word (width L) u) (C.eval xs u))) ∧
      Run.peak (Boot.next (parameter L) xs) Boot.live init t ≤ B ∧
      Boot.workspace (parameter L) xs init t ≤ 9*B+16 := by
  intro L C u D B init
  obtain ⟨hi, hd⟩ := visible w m cap h
  exact workspace (Boot.run (B := B) (run w m cap h) hg xs hi (Nat.le_max_left ..)
    (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4 hd) _) (Nat.le_max_right ..)))

#print axioms writes
#print axioms yields
#print axioms sends
#print axioms fits
#print axioms run
#print axioms exact_peak
#print axioms boot

end CCV.IndexExpr.Port
