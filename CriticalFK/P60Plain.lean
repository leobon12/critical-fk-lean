import CriticalFK.ST2Named
import CriticalFK.S01StatementsLocalLaws
import CriticalFK.S02StatementsSphere

noncomputable section
open MeasureTheory Set Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P60

/-- The field/area limit and metric realization have independent named inputs. -/
theorem T1_1_plain_of (h6 : S01.P2_6) (h9 : S01.P2_9)
    (hi : S02.U2_6_metric_input) (hm : S02.P2_16) : ST2.T1_1_plain := by
  rcases h6 with ⟨hsetup, _, _, _, _, hconv, huniq, hresample⟩
  rcases h9 with ⟨_, harea, _, hnondegenerate, _⟩
  refine ⟨{
    subcritical_setup := hsetup
    convergence := hconv
    unique_limit := huniq
    nondegenerate := hnondegenerate
    area := ⟨ST2.criticalArea, harea⟩
    resampling := hresample
    critical_metric_exists := hi.1
    metric := fun ξ D hD => ⟨ST2.criticalMetric D, hm.1 ξ D hD⟩ }, ?_⟩
  exact fun P hP => huniq P hP.convergence

/-- Select the single local rule supplied by L2.10, before quantifying over
reference sample spaces and fields. -/
theorem dgLocalAll_of (h : S02.L2_10) : ST2.DGLocalAll := by
  intro ξ D hD U
  apply Classical.epsilon_spec
  let M := S02.localMetric ξ D
  have hM := (h.2 ξ D hD).1
  refine ⟨fun f p => M U f p, ?_, ?_⟩
  · apply Measurable.of_eval
    intro p
    have he : Continuous (fun f : C(U × U, ℝ≥0∞) => f p) := by fun_prop
    exact he.measurable.comp (hM.measurable U)
  intro Ω _ P _ f hf
  filter_upwards [hM.reference P f hf U] with ω hω
  funext p
  exact (hω p.1 p.2).symm

end CriticalFK.P60
