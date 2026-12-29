import CriticalFK.P49WeakLaw
import CriticalFK.P49TripleLaw
import CriticalFK.P48SamplingKernel

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical ProbabilityTheory
namespace CriticalFK.P49
open ST2 S01

local instance SampleConvergenceInstance1 : MetricSpace Sphere := Lib.CurveBorel.sphMetric
local instance SampleConvergenceInstance2 : SecondCountableTopology Sphere := Lib.CurveBorel.sph_secondCountable

def appendThree (P : ProbabilityMeasure (ℝ × State)) :
    ProbabilityMeasure ((ℝ × State) × (Fin 3 → Sphere)) :=
  probabilityVersion ((P : Measure (ℝ × State)).bind
    (fun x => (threeAreaMarks (x.2.2 : Measure Sphere)).map (fun p => (x, p))))

theorem continuous_appendThree : Continuous appendThree := by
  let ν : ℝ × State → ProbabilityMeasure (Fin 3 → Sphere) :=
    fun x => probabilityVersion (threeAreaMarks (x.2.2 : Measure Sphere))
  have hc : Continuous ν := by
    simp only [ν, threeAreaMarks_eq_pi]
    exact (P48.continuous_iidSamples 3).comp (continuous_snd.comp continuous_snd)
  have he (x : ℝ × State) : (ν x : Measure (Fin 3 → Sphere)) =
      threeAreaMarks (x.2.2 : Measure Sphere) :=
    probabilityVersion_exact _ (threeAreaMarks_probability _)
  unfold appendThree
  simpa only [he] using P48.continuous_bind_append ν hc

theorem unweighted_sampledLaw_tendsto (h : S01.U2_4_Scalar) :
    Tendsto (fun γ => appendThree (probabilityVersion
      (shapeLaw.map (fun ω => (QGamma γ, subcriticalCylinderState γ ω)))))
      (𝓝[<] (2 : ℝ)) (𝓝 (appendThree (probabilityVersion
        (shapeLaw.map (fun ω => ((2 : ℝ), criticalCylinderState ω)))))) :=
  continuous_appendThree.continuousAt.tendsto.comp (charged_stateLaw_tendsto h)

end CriticalFK.P49
