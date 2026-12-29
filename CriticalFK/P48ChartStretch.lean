import CriticalFK.P48SphereSmooth

noncomputable section
open Set Filter Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P48
open ST2 S01 P10

theorem chartTransition_norm_sq (i j : Bool) {z : ℂ}
    (hz : chartPoint i z ≠ chartPole j) :
    ground (chartTransition i j z) * ‖fderiv ℝ (chartTransition i j) z‖ ^ 2 = ground z := by
  by_cases hij : i = j
  · unfold chartTransition
    simp only [ite_eq_left hij, fderiv_fun_id, ContinuousLinearMap.norm_id, one_pow, mul_one]
  · have hne := (chartTransition_valid i j hz).resolve_left hij
    unfold chartTransition
    simp only [ite_eq_right hij]
    rw [((hasDerivAt_inv hne).hasFDerivAt.restrictScalars ℝ).fderiv,
      ContinuousLinearMap.norm_restrictScalars, ContinuousLinearMap.norm_toSpanSingleton,
      norm_neg, norm_inv, norm_pow, ground_inversion z hne]
    field_simp

def chartStretch (f : Sphere → Sphere) (i j : Bool) (z : ℂ) : ℝ :=
  ground (chartRead f i j z) / ground z * ‖fderiv ℝ (chartRead f i j) z‖ ^ 2

theorem chartStretch_change_le {f : Sphere → Sphere} (hf : SmoothSphereMap f)
    (i j k l : Bool) {z : ℂ} (hx : chartPoint i z ≠ chartPole k)
    (hy : f (chartPoint i z) ≠ chartPole j) (hy' : f (chartPoint i z) ≠ chartPole l) :
    chartStretch f i j z ≤ chartStretch f k l (chartTransition i k z) := by
  let v := chartTransition i k z
  let w := chartRead f k l v
  have hv : chartPoint k v = chartPoint i z := by
    rw [show v = chartCoordinate k (chartPoint i z) from (chartCoordinate_chartPoint i k z).symm]
    exact chartPoint_coordinate k hx
  have hw : chartPoint l w = f (chartPoint i z) := by
    change chartPoint l (chartCoordinate l (f (chartPoint k v))) = _
    rw [hv, chartPoint_coordinate l hy']
  have hA := (chartTransition_smoothAt i k hx).differentiableAt (by simp)
  have hB := (smoothMap_chartAt hf k l (by rw [hv]; exact hy')).differentiableAt (by simp)
  have hC := (chartTransition_smoothAt l j (by rw [hw]; exact hy)).differentiableAt (by simp)
  have he : chartRead f i j =ᶠ[𝓝 z]
      fun a => chartTransition l j (chartRead f k l (chartTransition i k a)) := by
    filter_upwards [(isOpen_ne_fun (chartPoint_continuous i) continuous_const).mem_nhds hx,
      (chartDomain_isOpen hf.1 i l).mem_nhds hy'] with a ha hb
    exact chartRead_change f i j k l ha hb
  have hder := (hC.hasFDerivAt.comp z (hB.hasFDerivAt.comp z hA.hasFDerivAt)).congr_of_eventuallyEq he
  have hn : ‖fderiv ℝ (chartRead f i j) z‖ ≤
      ‖fderiv ℝ (chartTransition l j) w‖ *
        (‖fderiv ℝ (chartRead f k l) v‖ * ‖fderiv ℝ (chartTransition i k) z‖) := by
    rw [hder.fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
  have hn2 := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hn
  have hJ1 := chartTransition_norm_sq i k hx
  have hJ2 := chartTransition_norm_sq l j (by rw [hw]; exact hy)
  change ground v * _ = ground z at hJ1
  change ground (chartTransition l j w) * _ = ground w at hJ2
  have hD1 : ‖fderiv ℝ (chartTransition i k) z‖ ^ 2 = ground z / ground v :=
    (eq_div_iff (ne_of_gt (ground_pos v))).mpr (by nlinarith [hJ1])
  have hD2 : ‖fderiv ℝ (chartTransition l j) w‖ ^ 2 =
      ground w / ground (chartTransition l j w) :=
    (eq_div_iff (ne_of_gt (ground_pos _))).mpr (by nlinarith [hJ2])
  simp only [mul_pow] at hn2
  rw [hD1, hD2] at hn2
  unfold chartStretch
  rw [chartRead_change f i j k l hx hy']
  change ground (chartTransition l j w) / ground z * _ ≤ ground w / ground v * _
  calc
    _ ≤ ground (chartTransition l j w) / ground z *
        (ground w / ground (chartTransition l j w) *
          (‖fderiv ℝ (chartRead f k l) v‖ ^ 2 * (ground z / ground v))) :=
      mul_le_mul_of_nonneg_left hn2 (div_nonneg (ground_pos _).le (ground_pos _).le)
    _ = _ := by
      field_simp [ne_of_gt (ground_pos z), ne_of_gt (ground_pos v),
        ne_of_gt (ground_pos (chartTransition l j w))]
      rfl

theorem chartStretch_change {f : Sphere → Sphere} (hf : SmoothSphereMap f)
    (i j k l : Bool) {z : ℂ} (hx : chartPoint i z ≠ chartPole k)
    (hy : f (chartPoint i z) ≠ chartPole j) (hy' : f (chartPoint i z) ≠ chartPole l) :
    chartStretch f i j z = chartStretch f k l (chartTransition i k z) := by
  have hv : chartPoint k (chartTransition i k z) = chartPoint i z := by
    rw [← chartCoordinate_chartPoint, chartPoint_coordinate k hx]
  have hback : chartTransition k i (chartTransition i k z) = z := by
    rw [← chartCoordinate_chartPoint, hv, chartCoordinate_point]
  apply le_antisymm (chartStretch_change_le hf i j k l hx hy hy')
  have h := chartStretch_change_le hf k l i j
    (by rw [hv]; exact chartPoint_ne_pole i z) (by rwa [hv]) (by rwa [hv])
  rwa [hback] at h

def roundStretch (f : Sphere → Sphere) (x : Sphere) : ℝ :=
  chartStretch f (chartIndex x) (chartIndex (f x)) (chartCoordinate (chartIndex x) x)

theorem roundStretch_chart {f : Sphere → Sphere} (hf : SmoothSphereMap f)
    (i j : Bool) {z : ℂ} (hz : f (chartPoint i z) ≠ chartPole j) :
    roundStretch f (chartPoint i z) = chartStretch f i j z := by
  let x := chartPoint i z
  have h := chartStretch_change hf i j (chartIndex x) (chartIndex (f x))
    (ne_chartPole_chartIndex x) hz (ne_chartPole_chartIndex (f x))
  unfold roundStretch
  rw [chartCoordinate_chartPoint]
  exact h.symm

theorem chartStretch_continuousAt {f : Sphere → Sphere} (hf : SmoothSphereMap f)
    (i j : Bool) {z : ℂ} (hz : f (chartPoint i z) ≠ chartPole j) :
    ContinuousAt (chartStretch f i j) z := by
  have hψ := smoothMap_chartAt hf i j hz
  have hD : ContDiffAt ℝ (⊤ : ℕ∞) (fderiv ℝ (chartRead f i j)) z :=
    hψ.fderiv_right (by simp)
  exact ((ground_continuous.continuousAt.comp hψ.continuousAt).div
    ground_continuous.continuousAt (ne_of_gt (ground_pos z))).mul
    (hD.continuousAt.norm.pow 2)

theorem roundStretch_continuous {f : Sphere → Sphere} (hf : SmoothSphereMap f) :
    Continuous (roundStretch f) := by
  apply sphere_continuous_of_charts
  intro i
  apply continuous_iff_continuousAt.mpr
  intro z
  let j := chartIndex (f (chartPoint i z))
  have hz := ne_chartPole_chartIndex (f (chartPoint i z))
  apply (chartStretch_continuousAt hf i j hz).congr_of_eventuallyEq
  filter_upwards [(chartDomain_isOpen hf.1 i j).mem_nhds hz] with w hw
  exact roundStretch_chart hf i j hw

theorem smoothMap_derivative_bound {f : Sphere → Sphere} (hf : SmoothSphereMap f) :
    ∃ C ≥ 0, ∀ i j : Bool, ∀ z : ℂ, f (chartPoint i z) ≠ chartPole j →
      ground (chartRead f i j z) * ‖fderiv ℝ (chartRead f i j) z‖ ^ 2 ≤ C * ground z := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (roundStretch_continuous hf).continuousOn
  refine ⟨max C 0, le_max_right _ _, fun i j z hz => ?_⟩
  have h := ((le_abs_self (roundStretch f (chartPoint i z))).trans
    (hC (chartPoint i z) (mem_univ _))).trans (le_max_left C 0)
  rw [roundStretch_chart hf i j hz] at h
  unfold chartStretch at h
  apply (div_le_iff₀ (ground_pos z)).mp
  simpa only [div_mul_eq_mul_div] using h

end CriticalFK.P48
