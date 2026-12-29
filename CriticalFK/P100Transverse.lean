import CriticalFK.P110Trans
import CriticalFK.P105Lift

/-! The transverse averages of almost every lift are its radial path, at all places at once.
The analytic part is `P110.transverse_eq`. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint MoT
open scoped ENNReal NNReal
namespace CriticalFK.P100
open CriticalFK.S05

theorem transverse_lift {l : Lift} (h : P110.LatGood l.2) (u : ℝ) :
    transverseAverage (liftField l) u = l.1 u :=
  P110.transverse_eq h l.1.continuous u

theorem ae_transverse (γ : ℝ) :
    ∀ᵐ l ∂sigmaD γ, ∀ u, transverseAverage (liftField l) u = l.1 u := by
  rw [P105.sigmaD_eq]
  have a : ∀ᵐ l ∂(P105.radD (S05.drift γ)).prod (gaussField hWin latH), P110.LatGood l.2 :=
    Measure.quasiMeasurePreserving_snd.ae P110.ae_latGood
  filter_upwards [a] with l hl u using transverse_lift hl u

end CriticalFK.P100
#print axioms CriticalFK.P100.ae_transverse
