import CriticalFK.S12StatementsProjections

noncomputable section
open MeasureTheory
namespace CriticalFK.S12

/-- E7.1 semantic step, p.116. The symbolic integer interpreter agrees with
actual cyclic-slot counts on EVERY admissible exact realization of this history.
This obligation is distinct from the elementary fact that an affine expression
compiles to a matrix. It includes the actual unit defects and terminal sizes.
from: D7.10, U7.6a, U7.9a. -/
def E7_1_semantic {Ω R C Raw X : Type*} [MeasurableSpace Ω]
    {d r B : ℕ} {dim : Fin B → ℕ}
    (e : LocalReadoutExperiment Ω R C Raw X d r B dim) : Prop := ExactProjection e

/-- E7.1 actual projection, p.116. The actual retained O, computed from
raw slot realizations, equals MY+Ce+c. The equality is exact and unscaled;
raw minima and admissibility conditions remain outside the affine map.
from: E7.1-semantic, E7.1 (the general compiler identity). -/
def E7_1_actual {Ω R C Raw X : Type*} [MeasurableSpace Ω]
    {d r B : ℕ} {dim : Fin B → ℕ}
    (e : LocalReadoutExperiment Ω R C Raw X d r B dim) : Prop :=
  ∀ᵐ ω ∂e.law, ∀ realization ∈ e.admissible,
    e.actualParameters ω realization =
      (e.program ω).compile.M (e.Y realization) +
        (e.program ω).compile.C (e.discrepancy realization) + (e.program ω).compile.c

end CriticalFK.S12
