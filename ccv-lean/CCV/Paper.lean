import CCV.VerifiedParts
import CCV.Networks
import CCV.FullValue
import CCV.DraftCursor.Examples
import CCV.HistoryVerifier.Main
import CCV.HistoryVerifier.Checks
import CCV.MixedHistory.Main
import CCV.NoFanout.Main
import CCV.Pressure.Main

/-!
Joint audit of the CCV bounds and their applications. The dimensions are
public parameters; network syntax, external values and requested historical
observations are data. The controls in the main bounds are fixed before
the dimensions. `Capacity.blocks` and `Replay.sizeBits` express the integer
forms of the cube-root and logarithmic factors.

The formalization establishes the results using finite, rational arithmetic
and an ordered quadratic series solver. It is not a transcription of every
analytic intermediate statement in the manuscript.
-/

-- Boolean comparisons, explicit records and the single-tape named format.
#print axioms CCV.BooleanUniform.comparisons
#print axioms CCV.BooleanUniform.solve_iff
#print axioms CCV.BooleanUniform.reject_iff
#print axioms CCV.Headers.records
#print axioms CCV.Networks.boolean
#print axioms CCV.NamedCursor.Packet.named
#print axioms CCV.NamedCursor.Packet.decideTape_iff
#print axioms CCV.Headers.named
#print axioms CCV.Networks.named

-- Mixed networks, including the finite controller and whole-symbol read.
#print axioms CCV.MixedUniform.mixed
#print axioms CCV.MixedUniform.answer_list
#print axioms CCV.Headers.mixed
#print axioms CCV.Networks.query_list
#print axioms CCV.Networks.mixed
#print axioms CCV.ValueScan.whole_value

-- Strict ranking tables, not a sorting procedure for unranked values.
#print axioms CCV.DraftCursor.strict_rankings
#print axioms CCV.DraftCursor.round_robin
#print axioms CCV.DraftCursor.Examples.partial_round
#print axioms CCV.Picks.compatible_ef1

-- Conditional on a static supplier with a successful witness.
#print axioms CCV.HistoryVerifier.boolean_history
#print axioms CCV.HistoryVerifier.verifiable_descriptions
#print axioms CCV.MixedHistory.verifiable_descriptions
#print axioms CCV.NoFanout.run_nonexpansive
#print axioms CCV.NoFanout.run_no_fanout
#print axioms CCV.NoFanout.external_reloads

-- A scale obstruction for the specified representations, not a bound on
-- arbitrary algorithms for network evaluation.
#print axioms CCV.Pressure.fixed_network
#print axioms CCV.Pressure.prop_pressure
#print axioms CCV.Pressure.row_failure
#print axioms CCV.Pressure.log_pressure
#print axioms CCV.Pressure.fixed_factor_pressure
