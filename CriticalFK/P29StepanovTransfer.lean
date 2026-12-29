import CriticalFK.P29Density
import Mathlib.Analysis.Calculus.Rademacher

noncomputable section
open Set MeasureTheory Filter Topology Metric Asymptotics
open scoped ENNReal NNReal

namespace CriticalFK.P29

/-- Transfer differentiability from a Lipschitz extension at a density point.
The estimate at centers in `s` also controls points outside `s`, which is the
extra ingredient in Stepanov's theorem. -/
theorem hasFDerivAt_of_density_and_center_bound
    {f g : ℂ → ℂ} {Q s : Set ℂ} {x : ℂ} {C D : ℝ≥0}
    (hx : x ∈ s) (hxQ : x ∈ interior Q)
    (hcenter : ∀ z ∈ s, ∀ y ∈ Q, dist (f y) (f z) ≤ (C : ℝ) * dist y z)
    (hg : LipschitzWith D g) (heq : EqOn f g s)
    (hdensity : Tendsto (fun r : ℝ => volume (sᶜ ∩ closedBall x r) /
      volume (closedBall x r)) (𝓝[>] 0) (𝓝 0))
    {A : ℂ →L[ℝ] ℂ} (hd : HasFDerivAt g A x) : HasFDerivAt f A x := by
  have hzero : HasFDerivAt (fun y => f y - g y) (0 : ℂ →L[ℝ] ℂ) x := by
    rw [hasFDerivAt_iff_isLittleO, isLittleO_iff]
    intro c hc
    let ε : ℝ := min 1 (c / ((C : ℝ) + (D : ℝ) + 1))
    have hden : 0 < (C : ℝ) + (D : ℝ) + 1 := by positivity
    have hε : 0 < ε := lt_min zero_lt_one (div_pos hc hden)
    have hε1 : ε ≤ 1 := min_le_left _ _
    have hεc : ((C : ℝ) + (D : ℝ)) * ε ≤ c := by
      have hp := (le_div_iff₀ hden).mp (min_le_right 1
        (c / ((C : ℝ) + (D : ℝ) + 1)))
      change ε * ((C : ℝ) + (D : ℝ) + 1) ≤ c at hp
      nlinarith
    obtain ⟨δ, hδ, hδbound⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
      (eventually_near_set_of_density_compl_zero hdensity hε hε1)
    change 0 < δ at hδ
    obtain ⟨η, hη, hηQ⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hxQ)
    apply Metric.eventually_nhds_iff.mpr
    refine ⟨min δ η, lt_min hδ hη, ?_⟩
    intro y hy
    have hyQ : y ∈ Q := hηQ (lt_of_lt_of_le hy (min_le_right _ _))
    simp only [heq hx, sub_self, ContinuousLinearMap.zero_apply, sub_zero]
    by_cases hyx : y = x
    · simp [hyx, heq hx]
    have hr : 0 < dist y x := dist_pos.mpr hyx
    obtain ⟨z, hz, hzy⟩ := hδbound
      ⟨hr, lt_of_lt_of_le hy (min_le_left _ _)⟩ y (mem_sphere.mpr rfl)
    have hfg : ‖f y - g y‖ ≤ ((C : ℝ) + (D : ℝ)) * dist z y := by
      calc
        ‖f y - g y‖ = dist (f y) (g y) := (dist_eq_norm _ _).symm
        _ ≤ dist (f y) (f z) + dist (f z) (g y) := dist_triangle _ _ _
        _ ≤ (C : ℝ) * dist y z + (D : ℝ) * dist z y :=
          add_le_add (hcenter z hz y hyQ) (by rw [heq hz]; exact hg.dist_le_mul z y)
        _ = ((C : ℝ) + (D : ℝ)) * dist z y := by rw [dist_comm y z]; ring
    calc
      ‖f y - g y‖ ≤ ((C : ℝ) + (D : ℝ)) * dist z y := hfg
      _ ≤ ((C : ℝ) + (D : ℝ)) * (ε * dist y x) :=
        mul_le_mul_of_nonneg_left hzy.le (by positivity)
      _ ≤ c * ‖y - x‖ := by rw [← dist_eq_norm]; nlinarith
  have he : (fun y => g y + (f y - g y)) = f := by funext y; abel
  have hsum := hd.add hzero
  change HasFDerivAt (fun y => g y + (f y - g y)) (A + 0) x at hsum
  simpa only [he, add_zero] using hsum

/-- A measurable set of uniformly controlled centers consists almost
everywhere of ordinary differentiability points in the interior patch. -/
theorem ae_differentiableAt_on_center_set {f : ℂ → ℂ} {Q s : Set ℂ} {C : ℝ≥0}
    (hs : MeasurableSet s) (hsQ : s ⊆ Q)
    (hcenter : ∀ z ∈ s, ∀ y ∈ Q, dist (f y) (f z) ≤ (C : ℝ) * dist y z) :
    ∀ᵐ x ∂(volume : Measure ℂ), x ∈ s → x ∈ interior Q → DifferentiableAt ℝ f x := by
  have hlip : LipschitzOnWith C f s := LipschitzOnWith.of_dist_le_mul
    (fun x hx y hy => hcenter y hy x (hsQ hx))
  obtain ⟨g, hg, heq⟩ := hlip.extend_finite_dimension
  filter_upwards [hg.ae_differentiableAt (μ := volume),
    Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet volume hs.compl]
    with x hd hden hx hxQ
  have hden0 : Tendsto (fun r : ℝ => volume (sᶜ ∩ closedBall x r) /
      volume (closedBall x r)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Set.indicator_of_notMem (show x ∉ sᶜ from not_not.mpr hx)] using hden
  exact (hasFDerivAt_of_density_and_center_bound hx hxQ hcenter hg heq hden0
    hd.hasFDerivAt).differentiableAt

end CriticalFK.P29
