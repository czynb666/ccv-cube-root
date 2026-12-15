import CCV.LayerCursor.Family

namespace CCV.LayerCursor.Packed
open MuxCursor Replay SeriesDag RowLayout IndexExpr Model Generator

variable {a : Code}

/-- Each application executes `Boot.solve` on one request. In particular
    the function is not a precomputed vector of answers. -/
def reply (ha : Complete a) (w n m cap : Nat) (xs : List Bool) : Port → Bool :=
  Machine.bits (represents w n m cap) (ha.source w n m cap) xs

def solve (ha : Complete a) (w n cap : Nat) (desc ext : List Bool) :=
  Readout.decode w n desc.length (reply ha w n ext.length cap (desc ++ ext))

theorem reads (ha : Complete a) (w n m cap : Nat) (xs : List Bool) :
    Readout.Reads w n m cap xs (reply ha w n m cap xs) :=
  Machine.reads (represents w n m cap) (ha.source w n m cap) xs

theorem solve_eq (ha : Complete a) (w n cap : Nat) (desc ext : List Bool) :
    solve ha w n cap desc ext = Encoded.read w n cap desc ext :=
  (Readout.decode_eq (reads ha w n ext.length cap (desc ++ ext))).trans (BooleanGraph.solve_eq ..)

theorem solve_iff (ha : Complete a) (w n cap : Nat) (desc ext : List Bool) (out : Nat → Option Bool) :
    solve ha w n cap desc ext = some out ↔
      ∃ gs, Encoding.decodeBits w n desc = some gs ∧ Encoding.Inputs ext.length gs ∧
        gs.countP BGate.isCmp ≤ cap ∧ ∃ s, bRun (Encoding.codeInput ext) gs = some s ∧ s.out = out :=
  Readout.accept_iff (reads ha w n ext.length cap (desc ++ ext)) out

theorem reject_iff (ha : Complete a) (w n cap : Nat) (desc ext : List Bool) :
    solve ha w n cap desc ext = none ↔
      (desc.length ≠ n * Encoding.stride w ∨
        ∃ i, i < n ∧ (Encoding.readRow w i (Encoding.codeInput desc)).Malformed) ∨
      ∃ gs, Encoding.decodeBits w n desc = some gs ∧
        (¬ Encoding.Inputs ext.length gs ∨ cap < gs.countP BGate.isCmp ∨
          bRun (Encoding.codeInput ext) gs = none) :=
  Readout.reject_iff (reads ha w n ext.length cap (desc ++ ext))

theorem outputs (ha : Complete a) {w n cap : Nat} {desc ext : List Bool}
    {gs : List BGate} {s : Store Bool} (hd : Encoding.decodeBits w n desc = some gs)
    (hx : Encoding.Inputs ext.length gs) (hc : gs.countP BGate.isCmp ≤ cap)
    (hr : bRun (Encoding.codeInput ext) gs = some s) :
    let b := reply ha w n ext.length cap (desc ++ ext)
    b .flag = true ∧ Readout.ports n b = s.out ∧ ∀ p, p < 2*n →
      b (.present p) = (s.out p).isSome ∧ b (.value p) = (s.out p).getD false := by
  have hb := reads ha w n ext.length cap (desc ++ ext)
  obtain ⟨flag, ports⟩ := Readout.of_bRun hb hd hx hc hr
  exact ⟨flag, ports, fun _ hp => Readout.bits_of_bRun hb hd hx hc hr hp⟩

/-- The same run that returns the bit also witnesses the sum of the
    five tape maxima. No promise of validity or acceptance is needed. -/
theorem space (ha : Complete a) (w n m cap : Nat) (xs : List Bool) {q : Port} (hq : q.Valid n) :
    let z := encode w n m cap
    let u := Readout.pin w n m cap q
    let T := Capacity.blocks cap * sizeBits (inputs w n m)^3
    let init := Machine.start shape a z q
    ∃ t, Run.iter (Boot.next (parameter z) xs) init t = some (.eval
        (final (Machine.gates shape a) (word (Machine.width shape a z) u) (reply ha w n m cap xs q))) ∧
      Run.peak (Boot.next (parameter z) xs) Boot.live init t ≤ Machine.peakFactor shape a 6 * T ∧
      Boot.workspace (parameter z) xs init t ≤ Machine.factor shape a 6 * T :=
  Machine.space (represents w n m cap) (ha.source w n m cap) (bits w n m cap) xs hq

/-- One pair of finite controls and one constant for all shapes and
    requests. For a matching length, `L` is literally the data tape length.
    A wrong length rejects by the separate static check in `solve`. -/
theorem specified (ha : Complete a) :
    ∃ K, ∀ w n cap (desc ext : List Bool), desc.length = n * Encoding.stride w →
      let z := encode w n ext.length cap
      let xs := desc ++ ext
      let b := reply ha w n ext.length cap xs
      let W := Machine.width shape a z
      let f := (Machine.root shape).gen
      let g := Machine.gates shape a
      Readout.decode w n desc.length b = Encoded.read w n cap desc ext ∧
      ∀ q : Port, q.Valid n →
        let init := Boot.start f g (parameter z) (word W (Address.request q))
        let u := Readout.pin w n ext.length cap q
        ∃ t, Run.iter (Boot.next (parameter z) xs) init t =
            some (.eval (final g (word W u) (b q))) ∧
          Boot.workspace (parameter z) xs init t ≤ K * (Capacity.blocks cap * sizeBits xs.length ^ 3) := by
  refine ⟨Machine.factor shape a 6, ?_⟩
  intro w n cap desc ext len z xs b W f g
  refine ⟨solve_eq ha w n cap desc ext, ?_⟩
  intro q hq init u
  have hl : xs.length = inputs w n ext.length := by rw [List.length_append, len]; rfl
  rw [hl]
  obtain ⟨t, ht, _, cost⟩ := space ha w n ext.length cap xs hq
  exact ⟨t, ht, cost⟩

#print axioms reads
#print axioms solve_eq
#print axioms solve_iff
#print axioms reject_iff
#print axioms outputs
#print axioms space
#print axioms specified

end CCV.LayerCursor.Packed
