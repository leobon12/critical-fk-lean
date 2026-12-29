import CriticalFK.P1652Read
import CriticalFK.P192Intrinsic

/-! P1652: integrals over the placed area are continuous in the placement; weak convergence from countably many tests. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1652
open I01 P1382

def testFn (n : ℕ) : C(ST1.Sphere, ℝ) := TopologicalSpace.denseSeq C(ST1.Sphere, ℝ) n

instance src_area {k : ℕ} (M : ST1.F (ST4.size k)) :
    IsProbabilityMeasure (ST1.area (ST1.representative M).1.val) := (P266.FiniteMeasureFacts_holds.1 _ _).1

def areaInt (f : C(ST1.Sphere, ℝ)) {k : ℕ} (M : ST1.F (ST4.size k)) (H : C(Src M, ST1.Sphere)) : ℝ :=
  ∫ p, f (H p) ∂ST1.area (ST1.representative M).1.val

theorem areaInt_continuous (f : C(ST1.Sphere, ℝ)) {k : ℕ} (M : ST1.F (ST4.size k)) :
    Continuous (areaInt f M) := by
  refine continuous_of_dominated (bound := fun _ => ‖f‖)
    (fun H => (f.continuous.comp H.continuous).aestronglyMeasurable)
    (fun H => Eventually.of_forall fun p => f.norm_coe_le_norm _) (integrable_const _)
    (Eventually.of_forall fun p => f.continuous.comp (continuous_eval_const p))

theorem placed_integral {Ω : Type} [MeasurableSpace Ω] (y : RawSurfaceData Ω) (j : ℕ) (ω : Ω)
    (f : C(ST1.Sphere, ℝ)) :
    areaInt f _ (placeRead (partOf (rawStage y j ω))) =
      ∫ z, f z ∂S09.placedArea (y.finiteMarked j ω).1 (y.primary.placement ω j) := by
  rw [placeRead_eq]
  exact (integral_map (y.primary.placement ω j).continuous.measurable.aemeasurable
    f.continuous.aestronglyMeasurable).symm

theorem integral_near {μ : Measure ST1.Sphere} [IsProbabilityMeasure μ] (f g : C(ST1.Sphere, ℝ)) :
    |∫ z, f z ∂μ - ∫ z, g z ∂μ| ≤ dist f g := by
  have hi : ∀ h : C(ST1.Sphere, ℝ), Integrable h μ := fun h =>
    h.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← integral_sub (hi f) (hi g), ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := dist f g) (Eventually.of_forall fun z => ?_)).trans_eq (by simp)
  rw [← dist_eq_norm]
  exact ContinuousMap.dist_apply_le_dist z

/-- Probability measures on the sphere converge if the integrals of a dense sequence of functions do. -/
theorem weakly_of_tests {μ : ℕ → Measure ST1.Sphere} {ν : Measure ST1.Sphere}
    [∀ j, IsProbabilityMeasure (μ j)] [IsProbabilityMeasure ν]
    (h : ∀ n, Tendsto (fun j => ∫ z, testFn n z ∂μ j) atTop (𝓝 (∫ z, testFn n z ∂ν))) :
    S09.FiniteWeakly μ ν := by
  refine ⟨fun _ => inferInstance, inferInstance, fun f hf _ => Metric.tendsto_nhds.2 fun ε hε => ?_⟩
  let F : C(ST1.Sphere, ℝ) := ⟨f, hf⟩
  obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq C(ST1.Sphere, ℝ)).exists_dist_lt F
    (show 0 < ε / 3 by positivity)
  change dist F (testFn n) < _ at hn
  filter_upwards [Metric.tendsto_nhds.1 (h n) (ε / 3) (by positivity)] with j hj
  have h1 := integral_near (μ := μ j) F (testFn n)
  have h2 := integral_near (μ := ν) F (testFn n)
  rw [Real.dist_eq] at hj ⊢
  change |∫ z, F z ∂μ j - ∫ z, F z ∂ν| < ε
  rw [abs_le] at h1 h2
  rw [abs_lt] at hj ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, hj.1, hj.2]

end CriticalFK.P1652
