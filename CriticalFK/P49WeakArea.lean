import CriticalFK.P49StateMeasurable
import CriticalFK.P49ThreeMarks
import LQGMetric.Papers.DFGPS.T12P2D
import Mathlib.Topology.ContinuousMap.Compact

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical BoundedContinuousFunction
namespace CriticalFK.P49
open ST2 S01

local instance WeakAreaInstance1 : MetricSpace Sphere := Lib.CurveBorel.sphMetric
local instance WeakAreaInstance2 : SecondCountableTopology Sphere := Lib.CurveBorel.sph_secondCountable

theorem probability_integral_dist (μ : SphereProbability) (f g : C(Sphere, ℝ)) :
    |∫ x, f x ∂μ - ∫ x, g x ∂μ| ≤ ‖f - g‖ := by
  have hf : Integrable (fun x => f x) (μ : Measure Sphere) :=
    Integrable.of_bound f.continuous.aestronglyMeasurable ‖f‖
      (Eventually.of_forall f.norm_coe_le_norm)
  have hg : Integrable (fun x => g x) (μ : Measure Sphere) :=
    Integrable.of_bound g.continuous.aestronglyMeasurable ‖g‖
      (Eventually.of_forall g.norm_coe_le_norm)
  rw [← integral_sub hf hg, ← Real.norm_eq_abs]
  simpa using norm_integral_le_of_norm_le_const (μ := (μ : Measure Sphere))
    (Eventually.of_forall fun x => (f - g).norm_coe_le_norm x)

theorem probability_tendsto_of_dense {φ : ℕ → C(Sphere, ℝ)} (hφ : DenseRange φ)
    {μ : ℕ → SphereProbability} {ν : SphereProbability}
    (h : ∀ j, Tendsto (fun n => ∫ x, φ j x ∂μ n) atTop (𝓝 (∫ x, φ j x ∂ν))) :
    Tendsto μ atTop (𝓝 ν) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨j, hj⟩ := hφ.exists_dist_lt f.toContinuousMap (ε := ε / 3) (by positivity)
  have hj' : ‖f.toContinuousMap - φ j‖ < ε / 3 := by rwa [← dist_eq_norm]
  filter_upwards [Metric.tendsto_nhds.mp (h j) (ε / 3) (by positivity)] with n hn
  have h1 := probability_integral_dist (μ n) f.toContinuousMap (φ j)
  have h2 := probability_integral_dist ν f.toContinuousMap (φ j)
  rw [Real.dist_eq, abs_lt] at hn ⊢
  rw [abs_le] at h1 h2
  simp only [BoundedContinuousFunction.coe_toContinuousMap] at h1 h2
  change -ε < _ ∧ _ < ε
  constructor <;> linarith

/-- The norm field and weak area converge almost surely along a common
subsequence of every parameter sequence approaching two from below. -/
theorem scalar_common_subsequence (h : S01.U2_4_Scalar)
    {γ : ℕ → ℝ} (hγ : Tendsto γ atTop (𝓝[<] (2 : ℝ))) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ ω ∂shapeLaw,
      Tendsto (fun n => subcriticalCylinderState (γ (ns n)) ω)
        atTop (𝓝 (criticalCylinderState ω)) := by
  obtain ⟨φ, hφ⟩ := TopologicalSpace.exists_dense_seq C(Sphere, ℝ)
  obtain ⟨ms, hms, hm⟩ := (h.2.2.2.1.comp hγ).exists_seq_tendsto_ae
  obtain ⟨ks, hks, hk⟩ := LQGMetric.DFGPS.T12.exists_subseq_ae_tendsto_all
    (fun j => (h.2.2.2.2 (φ j)).comp (hγ.comp hms.tendsto_atTop))
  refine ⟨ms ∘ ks, hms.comp hks, ?_⟩
  filter_upwards [hm, hk] with ω hmω hkω
  exact (hmω.comp hks.tendsto_atTop).prodMk_nhds
    (probability_tendsto_of_dense hφ hkω)

end CriticalFK.P49
