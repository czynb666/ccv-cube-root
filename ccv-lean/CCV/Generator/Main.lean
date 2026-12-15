import CCV.Generator.Frozen
import CCV.Generator.Param
import CCV.Generator.Matrix
import CCV.Generator.Reduction
import CCV.Generator.MuxBoot
import CCV.Generator.Rows
import CCV.Generator.Stencil

namespace CCV.Generator

open CCV.Replay

theorem frozen_uniform {g : Gen} {family : Nat → Dag} {k c : Nat}
    (h : LogUniform g family k c) : LogUniform (Frozen.freeze g).machine family k c := by
  rw [Frozen.exact]
  exact h

theorem frozen_mux : LogUniform (Frozen.freeze Mux.program.compile).machine Mux.family 3 11 :=
  frozen_uniform Mux.uniform

#print axioms frozen_uniform
#print axioms frozen_mux

end CCV.Generator
