import CCV.NamedCursor.Bound

namespace CCV.NamedCursor
open Replay NamedGraph Generator

/-- A family indexed by its actual tape length can use Roots.selector
    literally. For independently supplied dimensions see Packet.named. -/
theorem tape_read (P : Plan) (z : Nat) (hz : z = tape (P.M z) (P.W z) (P.N z))
    (t : Bool) (xs : List Bool) :
    let m := P.M z
    let w := P.W z
    let n := P.N z
    let s := P.S z
    let a := P.complete
    let W := Bootstrap.width a Roots.selector P.degree z
    let init := Boot.start Roots.selector.pin.gen a.gen (parameter z) (word W (Roots.request m w n s t))
    ∃ u, Run.iter (Boot.next (parameter z) xs) init u =
        some (.eval (final a.gen (word W (Roots.address m w n s t))
          ((net m w n s).eval xs (Packet.pin m w n s t)))) ∧
      Run.peak (Boot.next (parameter z) xs) Boot.live init u ≤
        Bootstrap.work a Roots.selector P.degree z (limit m w n s) ∧
      Boot.workspace (parameter z) xs init u ≤
        Bootstrap.coefficient a Roots.selector P.degree 1 1 * Capacity.blocks s * sizeBits z^3 :=
  P.boot P.source hz (P.filled z) t xs

#print axioms Join.new_spec
#print axioms Last.uniform
#print axioms Plan.route_eq
#print axioms Plan.stitch_uniform
#print axioms Plan.reconnect
#print axioms Plan.Answers.parents
#print axioms Plan.tail_parents
#print axioms Engine.interpret
#print axioms Plan.encoder_uniform
#print axioms Plan.of_core
#print axioms Plan.source_spec
#print axioms Plan.all_gates
#print axioms Plan.raw_uniform
#print axioms Plan.exact_peak
#print axioms Plan.net_uniform
#print axioms tape_read
#print axioms Clip.raw_eq
#print axioms Packet.decode
#print axioms Packet.short
#print axioms Packet.gate
#print axioms Packet.bit
#print axioms Packet.history
#print axioms Packet.net_gate
#print axioms Packet.top_eq
#print axioms Packet.decideTape_eq
#print axioms Packet.decideTape_iff
#print axioms Packet.bounded
#print axioms Packet.named

end CCV.NamedCursor
