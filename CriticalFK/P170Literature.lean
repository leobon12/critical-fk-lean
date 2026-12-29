import CriticalFK.P170Chain
import CriticalFK.S08StatementsPalm

/-! P170: the two inputs from the literature on simple loop ensembles, as closed propositions
about the actual laws of `S08.SimpleCLEFamily`. -/
noncomputable section
open MeasureTheory Set
namespace CriticalFK.P170
open S08

/-- Kemppainen and Werner, "The nested simple conformal loop ensembles in the Riemann sphere"
(arXiv:1402.2433), Theorem 1, page 2: the law of the full-plane ensemble with `8/3 < κ ≤ 4` is
invariant under the Möbius maps of the sphere. Only translations and `κ < 4` are needed here. -/
def SphereTranslation : Prop :=
  ∀ ν νdisk, SimpleCLEFamily ν νdisk → ∀ κ ∈ Ioo (8 / 3 : ℝ) 4, TranslationInvariant (ν κ)

/-- The logarithmic span of the marked loop of the chain around the origin has a finite mean for
every `κ` (Schramm, Sheffield and Wilson, "Conformal radii for conformal loop ensembles",
arXiv:math/0611687, Theorem 1, page 3, gives the exponential tail of the increments of the
logarithmic conformal radius; the span is bounded by a sum of increments). `S08.P5_9b` states
this only for `κ` near `4`. -/
def SpanIntegrable : Prop :=
  ∀ ν νdisk, SimpleCLEFamily ν νdisk → ∀ κ ∈ Ioo (8 / 3 : ℝ) 4,
    Integrable (fun a : ChainShape => a.2.1) (chainShapeLaw (ν κ))

end CriticalFK.P170
