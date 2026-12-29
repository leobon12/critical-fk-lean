import CriticalFK.S12DefsMeasurable

noncomputable section
namespace CriticalFK.S12

/-- D7.5 code obligation, pp.111–112. The measurable finite-history code
retains all orientations, wraps, zero runs and unit conventions.
from: the explicit finite instruction coding. -/
def D7_5_code : Prop :=
  Function.Injective Mosaic.code ∧ MeasurableSet (Set.range Mosaic.code)

/-- D7.5 selection obligation, pp.111–112. A specified neutral selector is
Borel in the embedded/primary input and its fresh marks. It has no cost argument.
from: L7.2, ordinary jump matching and the fixed Borel version convention. -/
def D7_5_selection {I M : Type*} [MeasurableSpace I] [MeasurableSpace M]
    (s : ChartSelection I M) : Prop := s.Borel

end CriticalFK.S12
