import CriticalFK.P95Average
import CriticalFK.P06BallotTilt
import AllChargeCovariance.AdmLaw

/-! The joint law of the semicircle averages of the pinned Neumann field
at the integer scales, plain and under the endpoint tilt. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.S03F1
open LQGMetric (circleAvg)
open HigherDimLFPP PositiveQMetric
open scoped ENNReal Classical RealInnerProductSpace

namespace CriticalFK.P95

lemma measurable_average (t x : ℝ) : Measurable fun h : PlaneField => S04.semicircleAverage h t x := by
  have h1 := Lib.N76_1Readings.measurable_quantumCircle (⊤ : Window)
  have h2 : Measurable fun h : PlaneField => (h, (x : ℂ), Real.exp (-t)) :=
    measurable_id.prodMk measurable_const
  exact h1.comp h2

/-- The averages at the integer scales. -/
def path (x : ℝ) (h : PlaneField) (i : ℕ) : ℝ := S04.semicircleAverage h i x

lemma measurable_path (x : ℝ) : Measurable (path x) :=
  measurable_pi_iff.2 fun i => measurable_average i x

/-- **The joint law of all averages at `x`** is the one of the white-noise walk. -/
theorem path_law {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex 2 → Ω → ℝ}
    (hW : HigherDimLFPP.IsWhiteNoise P W) {κ : Rd 2 → ℝ} (hκ : IsLFPPKernel κ) (x : ℝ) :
    S04.pinnedLaw.map (path x) = P.map fun ω i => W (√2 • vec κ x i) ω := by
  obtain ⟨H, hH, -, hae⟩ :=
    LQGMetric.CircleAvg.exists_isGFFCircleAverage_normalized P40.wholePlaneLaw_normalized
  let q : Option ℕ → Ioi (0 : ℝ) × ℂ := fun o =>
    o.elim (⟨4, by norm_num⟩, 0) fun i => (⟨Real.exp (-(i : ℝ)), Real.exp_pos _⟩, (x : ℂ))
  let X : Option ℕ → PlaneField → ℝ := fun o h => circleAvg h (q o).1 (q o).2
  let Y : Option ℕ → Ω → ℝ := fun o => W (circVec κ (q o).1 (q o).2)
  have hXm : ∀ o, Measurable (X o) := fun o => LQGMetric.measurable_circleAvg_left _ _
  have hXH : ∀ o, X o =ᵐ[S01.wholePlaneLaw] H (q o).1 (q o).2 := fun o =>
    (hae _ (q o).1.2 _).symm
  have hlaw : S01.wholePlaneLaw.map (fun h o => X o h) = P.map fun ω o => Y o ω := by
    refine AllChargeCovariance.Adm.map_eq_of_cov
      ((hH.isGaussianProcess.comp_right q).congr fun o => (hXH o).symm)
      (hW.isGaussianProcess_comp _) hXm (fun o => hW.measurable _) (fun o => ?_) fun o o' => ?_
    · rw [integral_congr_ae (hXH o), hH.integral_eq_zero _ (q o).1.2]
      exact (hW.integral_eq_zero _).symm
    · rw [covariance_congr_ae (hXH o) (hXH o'), hH.covariance_eq _ (q o).1.2 _ (q o').1.2]
      exact ((hW.cov_eq _ _).trans (inner_circVec hκ (q o).1.2 (q o').1.2 _ _)).symm
  let G : (Option ℕ → ℝ) → ℕ → ℝ := fun c i => √2 * (c (some i) - c none)
  have hG : Measurable G := by
    refine measurable_pi_iff.2 fun i => ?_
    have h2 : Measurable fun c : Option ℕ → ℝ => c (some i) - c none :=
      (measurable_pi_apply (some i)).sub (measurable_pi_apply none)
    exact h2.const_mul √2
  have h1 := congrArg (Measure.map G) hlaw
  rw [Measure.map_map hG (measurable_pi_iff.2 hXm),
    Measure.map_map hG (measurable_pi_iff.2 fun o => hW.measurable _)] at h1
  rw [pinnedLaw_eq, Measure.map_map (measurable_path x) measurable_fold]
  refine (Measure.map_congr ?_).trans (h1.trans (Measure.map_congr ?_))
  · filter_upwards [P40.ae_planeCircleGood] with h hh
    funext i
    exact average_fold hh i x
  · filter_upwards [ae_all_iff.2 fun i : ℕ => hW.smul_ae √2 (vec κ x i),
      ae_all_iff.2 fun i : ℕ => hW.sub_ae (circVec κ (Real.exp (-(i : ℝ))) (x : ℂ))
        (circVec κ 4 0)] with ω h2 h3
    funext i
    have h2 := h2 i
    have h3 := h3 i
    simp only [Function.comp_apply, G, q, Option.elim]
    rw [h2, vec, h3]

lemma variance_eq {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex 2 → Ω → ℝ}
    (hW : HigherDimLFPP.IsWhiteNoise P W) {κ : Rd 2 → ℝ} (hκ : IsLFPPKernel κ) (x : ℝ) (n : ℕ) :
    S04.averageVariance n x = ‖√2 • vec κ x n‖ ^ 2 := by
  have hm : Measurable fun c : ℕ → ℝ => c n ^ 2 := (measurable_pi_apply n).pow_const 2
  have h := congrArg (fun μ : Measure (ℕ → ℝ) => ∫ c, c n ^ 2 ∂μ) (path_law hW hκ x)
  rw [integral_map (measurable_path x).aemeasurable hm.aestronglyMeasurable,
    integral_map (measurable_pi_iff.2 fun i => hW.measurable _).aemeasurable
      hm.aestronglyMeasurable] at h
  rw [← hW.variance_eq, variance_of_integral_eq_zero (hW.measurable _).aemeasurable
    (hW.integral_eq_zero _)]
  exact h

lemma density_transfer {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    {Y : α → β} (hY : Measurable Y) {g : β → ℝ≥0∞} (hg : Measurable g) {E : Set β}
    (hE : MeasurableSet E) :
    μ.withDensity (fun a => g (Y a)) (Y ⁻¹' E) = (μ.map Y).withDensity g E := by
  rw [withDensity_apply _ (hY hE), withDensity_apply _ hE, setLIntegral_map hE hg hY]

/-- The endpoint-tilted law of the averages is the endpoint-tilted walk. -/
theorem tilt_eq {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex 2 → Ω → ℝ}
    (hW : HigherDimLFPP.IsWhiteNoise P W) {κ : Rd 2 → ℝ} (hκ : IsLFPPKernel κ) (x : ℝ) (n : ℕ)
    {s : ℕ → WhiteNoiseIndex 2} {f : WhiteNoiseIndex 2}
    (hs : ∀ i, P06.semicircleVector s f i = √2 • vec κ x i) {E : Set (ℕ → ℝ)}
    (hE : MeasurableSet E) :
    S04.gaussianTilt 1 n x (path x ⁻¹' E) =
      P06.endpointTilt P W s f n ((fun ω i => W (P06.semicircleVector s f i) ω) ⁻¹' E) := by
  let g : (ℕ → ℝ) → ℝ≥0∞ := fun c =>
    ENNReal.ofReal (Real.exp (c n - ‖√2 • vec κ x n‖ ^ 2 / 2))
  have hg : Measurable g :=
    (((measurable_pi_apply n).sub_const _).exp).ennreal_ofReal
  have h1 : S04.gaussianTilt 1 n x = S04.pinnedLaw.withDensity fun h => g (path x h) := by
    simp only [S04.gaussianTilt, variance_eq hW hκ, g, path, one_mul, one_pow]
  have h2 : P06.endpointTilt P W s f n =
      P.withDensity fun ω => g ((fun ω i => W (√2 • vec κ x i) ω) ω) := by
    simp only [P06.endpointTilt, hs, g]
  simp only [hs]
  rw [h1, h2, density_transfer (measurable_path x) hg hE, path_law hW hκ x]
  exact (density_transfer (Y := fun ω i => W (√2 • vec κ x i) ω)
    (measurable_pi_iff.2 fun i => hW.measurable _) hg hE).symm

end CriticalFK.P95
