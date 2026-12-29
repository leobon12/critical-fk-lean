import CriticalFK.P283Area
import CriticalFK.P98AreaPack
import CriticalFK.P149BoundaryLaw
import CriticalFK.P99Unit

/-! P280, 2: at `γ = 2` the perimeter of the disk of weight 2 has a moment of order 1/2: the area has a moment of order 3/8, and the ratio
area/perimeter² has an inverse exponential law. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal
namespace CriticalFK.P280
open CriticalFK.S04 (stripNoiseLaw stripShape)
open CriticalFK.P98

theorem area_two : ∫⁻ ω, S04.shapeArea 2 ω ^ (3 / 8 : ℝ) ∂stripNoiseLaw < ⊤ := by
  obtain ⟨γ₀, hγ₀, C, hC, h1⟩ := P283.area_moment (q := 3 / 8) (by norm_num) (by norm_num)
  have hD : IsOpen (points quantumStrip) := quantumStrip.isOpen
  have h4 := moment_limit hD Subset.rfl area_local (ae_of_all _ fun ω K hK hKU => area_fin₂ _ hK hKU)
    (Eventually.of_forall fun γ => (measurable_areaM γ hD.measurableSet).aemeasurable) (q := 3 / 8) (by norm_num) (C := C)
    ((Ioo_near hγ₀.2).mono fun γ hγ =>
      (lintegral_mono fun ω => ENNReal.rpow_le_rpow (measure_mono (subset_univ _)) (by norm_num)).trans (h1 γ hγ))
  refine lt_of_le_of_lt (le_trans (le_of_eq (lintegral_congr fun ω => ?_)) h4) hC
  show areaM 2 ω univ ^ _ = _
  rw [inter_eq (area_off 2 _ le_rfl) univ, univ_inter]

/-- Mean of an exponential variable is finite. -/
theorem exp_mean : ∫⁻ e, ENNReal.ofReal e ∂gammaMeasure 1 1 < ⊤ := by
  have hm : Measurable fun e : ℝ => ENNReal.ofReal e := ENNReal.measurable_ofReal
  have hd : Measurable (gammaPDF 1 1) := (measurable_gammaPDFReal 1 1).ennreal_ofReal
  have hi := Real.GammaIntegral_convergent (s := 2) (by norm_num)
  have h0 : ∫⁻ e in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-e) * e ^ ((2 : ℝ) - 1)) < ⊤ := by
    have := hi.2
    rw [hasFiniteIntegral_iff_ofReal ((ae_restrict_mem measurableSet_Ioi).mono fun e (he : 0 < e) => by
      show 0 ≤ Real.exp (-e) * e ^ _; positivity)] at this
    exact this
  rw [gammaMeasure, lintegral_withDensity_eq_lintegral_mul _ hd hm]
  refine lt_of_le_of_lt ?_ h0
  rw [← lintegral_indicator measurableSet_Ioi]
  refine lintegral_mono fun e => ?_
  show gammaPDF 1 1 e * ENNReal.ofReal e ≤ _
  rcases le_or_gt e 0 with he | he
  · rw [ENNReal.ofReal_of_nonpos he, mul_zero]; exact bot_le
  · rw [indicator_of_mem (show e ∈ Ioi (0 : ℝ) from he), gammaPDF_of_nonneg he.le, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    norm_num [Real.Gamma_one]

/-- **The moment of order 1/2 of the critical perimeter.** -/
theorem perimeter_half : ∫⁻ ω, S04.shapePerimeter 2 ω ^ (1 / 2 : ℝ) ∂stripNoiseLaw < ⊤ := by
  have hU := P149.untilted_limit
  obtain ⟨hb, -, -, hlaw, hdiv⟩ := P99.U4_2_unit_limit_of hU P149.vanishing_tilt
  set b := S04.boundaryScaleCritical
  have hval := (hU.2.1 2 (Or.inr rfl)).2.2
  have mR : Measurable (P99.ratio 2) := P99.measurable_ratio hU (Or.inr rfl)
  have mA : Measurable (S04.shapeArea 2) := P99.measurable_shapeArea 2
  -- the inverse ratio
  have hinv : ∫⁻ ω, ENNReal.ofReal (P99.ratio 2 ω)⁻¹ ∂stripNoiseLaw < ⊤ := by
    have md : Measurable fun e : ℝ => b ^ 2 / e := measurable_const.div measurable_id
    have mg : Measurable fun x : ℝ => ENNReal.ofReal x⁻¹ := measurable_inv.ennreal_ofReal
    have h1 : stripNoiseLaw.map (P99.ratio 2) = (gammaMeasure 1 1).map fun e => b ^ 2 / e := by
      rw [← (hdiv b hb).2]; exact hlaw
    rw [← lintegral_map mg mR, h1, lintegral_map mg md]
    have e : ∀ e : ℝ, ENNReal.ofReal (b ^ 2 / e)⁻¹ = ENNReal.ofReal (b ^ 2)⁻¹ * ENNReal.ofReal e := fun e => by
      rw [← ENNReal.ofReal_mul (by positivity), inv_div, div_eq_inv_mul]
    simp_rw [e]
    rw [lintegral_const_mul _ ENNReal.measurable_ofReal]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top exp_mean
  -- pointwise: `V^{1/2} ≤ 1 + A^{3/8} + R⁻¹`
  refine lt_of_le_of_lt (lintegral_mono_ae (g := fun ω => 1 + (S04.shapeArea 2 ω ^ (3 / 8 : ℝ) + ENNReal.ofReal (P99.ratio 2 ω)⁻¹)) ?_) ?_
  · filter_upwards [hval] with ω hω
    have v0 := ENNReal.toReal_pos hω.2.2.1.ne' hω.2.2.2.ne
    have a0 := ENNReal.toReal_pos hω.1.ne' hω.2.1.ne
    unfold P99.ratio
    generalize hv : (S04.shapePerimeter 2 ω).toReal = v at v0
    generalize hα : (S04.shapeArea 2 ω).toReal = α at a0
    rw [← ENNReal.ofReal_toReal hω.2.2.2.ne, ← ENNReal.ofReal_toReal hω.2.1.ne, hv, hα, ENNReal.ofReal_rpow_of_pos v0,
      ENNReal.ofReal_rpow_of_pos a0, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [inv_div]
    -- if `V^{1/2} ≤ A^{3/8}` fine; else `A < V^{4/3}` and `V²/A > V^{2/3}`
    by_cases h1 : v ≤ 1
    · have : v ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one v0.le h1 (by norm_num)
      have : 0 ≤ α ^ (3 / 8 : ℝ) + v ^ 2 / α := by positivity
      linarith
    push Not at h1
    by_cases h2 : v ^ (4 / 3 : ℝ) ≤ α
    · have h3 := Real.rpow_le_rpow (by positivity) h2 (show (0 : ℝ) ≤ 3 / 8 by norm_num)
      rw [← Real.rpow_mul v0.le, show (4 / 3 : ℝ) * (3 / 8) = 1 / 2 by norm_num] at h3
      have : 0 ≤ v ^ 2 / α := by positivity
      linarith
    · push Not at h2
      have h3 : v ^ (1 / 2 : ℝ) ≤ v ^ 2 / α := by
        rw [le_div_iff₀ a0]
        calc v ^ (1 / 2 : ℝ) * α ≤ v ^ (1 / 2 : ℝ) * v ^ (4 / 3 : ℝ) := by gcongr
          _ = v ^ (11 / 6 : ℝ) := by rw [← Real.rpow_add v0]; norm_num
          _ ≤ v ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1.le (by norm_num)
          _ = v ^ 2 := by norm_cast
      have : 0 ≤ α ^ (3 / 8 : ℝ) := by positivity
      linarith
  · rw [lintegral_add_left measurable_const, lintegral_add_left (mA.pow_const _), lintegral_const, measure_univ, mul_one]
    exact ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, ENNReal.add_lt_top.2 ⟨area_two, hinv⟩⟩

end CriticalFK.P280
