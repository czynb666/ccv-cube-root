import CCV.Model.Main
import CCV.Picks.Main
import CCV.Words.Main
import CCV.Replay.Main
import CCV.BooleanGraph
import CCV.BooleanUniform
import CCV.NamedGraph.Roots
import CCV.NamedCursor.Main
import CCV.SeriesDag.Main
import CCV.Mantissa.Main
import CCV.RowLayout.Main
import CCV.Generator.Main
import CCV.Registers.Main
import CCV.IndexExpr.Main
import CCV.TreeCursor.Main
import CCV.MuxCursor.Main
import CCV.Four.Main
import CCV.Ball.Main
import CCV.Spin.Main
import CCV.Slots.Main
import CCV.Congruence.Main
import CCV.MixedInput.Main
import CCV.MixedTensor.Main
import CCV.MixedDag.Main
import CCV.MixedCoefficients.Main
import CCV.MixedClear.Main
import CCV.MixedTail.Main
import CCV.MixedBridge.Main
import CCV.MixedSchedule.Main
import CCV.MixedBoot.Main
import CCV.MixedKernel.Main
import CCV.MixedProbe.Main
import CCV.MixedStatic.Main
import CCV.MixedInvRoute.Main
import CCV.MixedOut.Main
import CCV.MixedGraph.Checks
import CCV.FullGraph.Answers
import CCV.Lift.Main
import CCV.Capacity.Main
import CCV.Prefix.Main
import CCV.Encoding.Front

/- Joint theorem and component audit. Each graph encoding has its own
   fixed gate and output controllers, processing every supported shape. -/
#print axioms CCV.Model.Named.ordinary
#print axioms CCV.Model.Named.compile_mixed
#print axioms CCV.Picks.roundRobin
#print axioms CCV.Words.Bits.divide_cubic
#print axioms CCV.Words.Bits.grid_optimal
#print axioms CCV.Replay.LogUniform.evaluate
#print axioms CCV.BooleanValue.named_correct
#print axioms CCV.BooleanInput.evaluate_iff
#print axioms CCV.BooleanInput.reject_iff
#print axioms CCV.BooleanInput.OrderedPairs.value_iff
#print axioms CCV.IntegerValue.integer_bounds
#print axioms CCV.IntegerValue.evaluate_iff
#print axioms CCV.IntegerValue.OrderedPairs.value_iff
#print axioms CCV.SeriesDag.Encoded.fixed_family
#print axioms CCV.BooleanGraph.budget
#print axioms CCV.BooleanGraph.pins
#print axioms CCV.BooleanGraph.solve_iff
#print axioms CCV.BooleanGraph.reject_iff
#print axioms CCV.StageCursor.all_gates
#print axioms CCV.BooleanUniform.complete
#print axioms CCV.BooleanUniform.uniform
#print axioms CCV.BooleanUniform.solve_iff
#print axioms CCV.BooleanUniform.reject_iff
#print axioms CCV.BooleanUniform.comparisons
#print axioms CCV.NamedGraph.solve_iff
#print axioms CCV.NamedGraph.reject_iff
#print axioms CCV.NamedGraph.fixed_family
#print axioms CCV.NamedGraph.Roots.output_machine
#print axioms CCV.NamedCursor.Plan.net_uniform
#print axioms CCV.NamedCursor.Packet.history
#print axioms CCV.NamedCursor.Packet.decideTape_iff
#print axioms CCV.NamedCursor.Packet.named
#print axioms CCV.Registers.Query.uniform
#print axioms CCV.IndexExpr.output_machine
#print axioms CCV.TreeCursor.Graph.pair_runs
#print axioms CCV.MuxCursor.Graph.packRuns
#print axioms CCV.MuxCursor.Linked.one_hop
#print axioms CCV.Spin.exact_readout
#print axioms CCV.Slots.Mix.frozen_rows
#print axioms CCV.Slots.Mix.solve_eq
#print axioms CCV.Congruence.state_fits
#print axioms CCV.Congruence.solve_eq
#print axioms CCV.MixedInput.fixed_family
#print axioms CCV.MixedInput.parameter_bounds
#print axioms CCV.MixedInput.layout
#print axioms CCV.MixedInput.evaluate_iff
#print axioms CCV.MixedBridge.integer_correct
#print axioms CCV.MixedBridge.run_iff
#print axioms CCV.MixedBridge.reject_iff
#print axioms CCV.MixedBridge.stage_word
#print axioms CCV.MixedBridge.physical_step
#print axioms CCV.MixedBridge.update_budget
#print axioms CCV.MixedBridge.loop_spec
#print axioms CCV.MixedBridge.producer
#print axioms CCV.MixedBridge.rounds_spec
#print axioms CCV.MixedGraph.graph_spec
#print axioms CCV.MixedGraph.raw_result
#print axioms CCV.MixedGraph.pin_bounds
#print axioms CCV.MixedGraph.solve_iff
#print axioms CCV.MixedGraph.reject_iff
#print axioms CCV.MixedGraph.value_bit
#print axioms CCV.MixedGraph.archive_bits
#print axioms CCV.MixedGraph.fixed_family
#print axioms CCV.FullGraph.producer
#print axioms CCV.FullGraph.graph_spec
#print axioms CCV.MixedCursor.tick_models
#print axioms CCV.MixedCursor.produce_models
#print axioms CCV.MixedCursor.iterate_models
#print axioms CCV.FullGraph.Packet.gate
#print axioms CCV.FullGraph.Packet.correct
#print axioms CCV.FullGraph.Packet.runs
#print axioms CCV.MixedUniform.answer_list
#print axioms CCV.MixedUniform.mixed
