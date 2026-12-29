import CriticalFK.P48PullbackMeasurableBase
import CriticalFK.P48PullbackContinuity
import Mathlib.MeasureTheory.Measure.SeparableMeasure

noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P48
open ST2 S01 P10

local instance measurableHMinusOneNormedAddCommGroup : NormedAddCommGroup HMinusOne := inferInstance
local instance measurableHMinusOneNormedSpace : NormedSpace ℝ HMinusOne := inferInstance

theorem hMinusOne_secondCountable : SecondCountableTopology HMinusOne := by
  let : CompleteSpace HOne :=
    (Submodule.isClosed_topologicalClosure (Submodule.span ℝ (range jetLp))).completeSpace_coe
  exact (InnerProductSpace.toDual ℝ HOne).symm.toHomeomorph.isEmbedding.secondCountableTopology

theorem scalarPullback_measurable_fixed (H : HMinusOne) :
    Measurable (fun f : SmoothDiffeomorphism => scalarPullback f.val H) := by
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp (smoothRegular_dense H)
  have hm (n : ℕ) : Measurable (fun f : SmoothDiffeomorphism => scalarPullback f.val (u n)) := by
    obtain ⟨r, hr, he⟩ := hu n
    rw [← he]
    exact scalarPullback_regular_measurable r hr.1
  apply measurable_of_tendsto_metrizable hm
  apply tendsto_pi_nhds.mpr
  intro f
  exact (scalarPullbackCLM f.val).continuous.tendsto H |>.comp hlim

theorem scalarPullback_measurable : Measurable
    (fun p : SmoothDiffeomorphism × HMinusOne => scalarPullback p.1.val p.2) := by
  let : SecondCountableTopology HMinusOne := hMinusOne_secondCountable
  have h := measurable_uncurry_of_continuous_of_measurable
    (u := fun H : HMinusOne => fun f : SmoothDiffeomorphism => scalarPullback f.val H)
    (fun f => (scalarPullbackCLM f.val).continuous) scalarPullback_measurable_fixed
  exact h.comp measurable_swap

theorem chargedPullback_measurable : Measurable
    (fun p : ℝ × SmoothDiffeomorphism × HMinusOne => chargedPullback p.1 p.2.1.val p.2.2) := by
  let : SecondCountableTopology HMinusOne := hMinusOne_secondCountable
  exact (scalarPullback_measurable.comp measurable_snd).add
    (charge_measurable.comp (measurable_fst.prodMk measurable_snd.fst))

end CriticalFK.P48
