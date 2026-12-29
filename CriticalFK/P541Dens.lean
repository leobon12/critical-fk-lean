import CriticalFK.P541Rings
import CriticalFK.P350Normal
import CriticalFK.P49RoundL2
import CriticalFK.P30Ten2
import CriticalFK.P46CoordinateGroup

/-! P541: `S16.DensityBudgets` for charts which converge uniformly to a Möbius map. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P541
open CriticalFK.S15 CriticalFK.P30

/-- The chord is not longer than the curve. -/
theorem chord_le {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] (γ : Curve X) (s t : Time) :
    ENNReal.ofReal (dist (γ s) (γ t)) ≤ arcMeasure γ univ := by
  rw [arcMeasure_univ_eq, ← edist_dist]
  exact eVariationOn.edist_le γ (mem_univ s) (mem_univ t)

theorem roundArea_lt_top : roundArea univ < ∞ := by
  have h1 : Integrable (fun z : ℂ => ST2.ground z * (‖z‖ + ‖z‖⁻¹)) := P49.round_envelope_integrable
  have h2 : ∫⁻ z : ℂ, ENNReal.ofReal (ST2.ground z) < ∞ := by
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) h1.lintegral_lt_top
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℂ))] with z hz
    refine ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right (by unfold ST2.ground; positivity) ?_)
    have h3 : 0 < ‖z‖ := norm_pos_iff.2 hz
    rcases le_total 1 ‖z‖ with h | h
    · linarith [inv_pos.2 h3]
    · linarith [(one_le_inv₀ h3).2 h]
  rw [roundArea, Measure.map_apply measurable_pt MeasurableSet.univ, preimage_univ, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  exact h2

section
attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric

/-- Curves which advance are long in the target. -/
theorem advance_of_tendsto {f : ℕ → ST2.Sphere ≃ₜ ST2.Sphere} {M : ST2.Sphere ≃ₜ ST2.Sphere}
    (h : TendstoUniformly (fun n => f n) M atTop) {δ : ℝ} (hδ : 0 < δ) :
    ∃ a E : ℝ≥0∞, 0 < a ∧ 0 < E ∧ E < ∞ ∧
      ∀ᶠ n in atTop, S16.ELBudget (S16.mappedFamily (f n) (S16.sphericalAdvance δ)) a E := by
  have h' : TendstoUniformly (fun n => (f n).symm) M.symm atTop := by
    refine P350.uniform_symm (f := fun n => (f n).symm) (H := M) ?_
    simpa using h
  obtain ⟨δ', hδ', hu⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous M.symm.continuous) (δ / 3) (by positivity)
  have hpos : 0 < roundArea univ := by
    obtain ⟨ρ, hρ⟩ := exists_density_round
    refine pos_iff_ne_zero.2 fun h0 => hρ.2.1.ne' ?_
    rw [Measure.measure_univ_eq_zero.1 h0]; simp [S15.energy]
  refine ⟨ENNReal.ofReal δ', roundArea univ, ENNReal.ofReal_pos.2 hδ', hpos, roundArea_lt_top, ?_⟩
  filter_upwards [Metric.tendstoUniformly_iff.1 h' (δ / 3) (by positivity)] with n hn
  have hen : S15.energy roundArea (fun _ => 1) = roundArea univ := by simp [S15.energy]
  refine ⟨fun _ => 1, ⟨measurable_const, by rw [hen]; exact hpos, by rw [hen]; exact roundArea_lt_top⟩, hen.le, ?_⟩
  rintro _ ⟨γ, ⟨s, t, hst⟩, rfl⟩
  have e : lineIntegral (fun _ => 1) ((⟨f n, (f n).continuous⟩ : C(ST2.Sphere, ST2.Sphere)).comp γ) =
      arcMeasure ((⟨f n, (f n).continuous⟩ : C(ST2.Sphere, ST2.Sphere)).comp γ) univ := by simp [lineIntegral]
  rw [e]
  refine le_trans ?_ (chord_le _ s t)
  refine ENNReal.ofReal_le_ofReal ?_
  by_contra hlt
  push Not at hlt
  have h1 := hu hlt
  have h2 := hn (f n (γ s))
  have h3 := hn (f n (γ t))
  rw [Homeomorph.symm_apply_apply] at h2 h3
  have h4 := dist_triangle4 (γ s) (M.symm (f n (γ s))) (M.symm (f n (γ t))) (γ t)
  have h5 : δ ≤ dist (γ s) (γ t) := hst
  rw [dist_comm] at h2
  have h6 : dist (M.symm (f n (γ s))) (M.symm (f n (γ t))) < δ / 3 := h1
  linarith

end

/-- **The budgets follow from the convergence.** -/
theorem densityBudgets_of_tendsto (f : ℕ → ST2.Sphere ≃ₜ ST2.Sphere) (M : ST2.Sphere ≃ₜ ST2.Sphere)
    (hM : ST2.IsMobius M) (h : TendstoUniformly (fun n => f n) M atTop) : S16.DensityBudgets f := by
  refine ⟨fun δ hδ => ?_, fun χ hχ K _ q hq => ?_⟩
  · have h' := h
    rw [uniformity_eq] at h'
    exact advance_of_tendsto h' hδ
  · have hN : ST2.IsMobius (χ.trans M) := P46.isMobius_trans M χ hM hχ
    have hu : TendstoUniformly (fun n => χ.trans (f n)) (χ.trans M) atTop := h.comp χ
    have hpi := Real.pi_pos
    set c : ℝ≥0∞ := ENNReal.ofReal (((q - 1) / 3) ^ 2 / (Real.pi * ((1 + 2 * q) / 3) ^ 2)) with hc
    have h1 : 0 < (q - 1) / 3 := by linarith
    have h2 : 0 < (1 + 2 * q) / 3 := by linarith
    have hc0 : 0 < c := ENNReal.ofReal_pos.2 (by positivity)
    refine ⟨1, 2 / c, one_pos, ENNReal.div_pos two_ne_zero ENNReal.ofReal_ne_top,
      ENNReal.div_lt_top (by norm_num) hc0.ne', fun x r hr _ => ?_⟩
    filter_upwards [rings_of_tendsto hN hu (x := x) hr hq] with n hn
    exact budget_of_le hc0 ENNReal.ofReal_ne_top hn

end CriticalFK.P541
