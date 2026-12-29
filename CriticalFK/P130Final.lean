import CriticalFK.P130Moments2
import CriticalFK.P130Main
import CriticalFK.S04Statements4

/-! P130: the moments of the access constant, and the three statements of the task. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal
namespace CriticalFK.P130
open CriticalFK.S04 CriticalFK.S06

/-- The inverse unit conversion is bounded near the critical parameter. -/
theorem scale_bound (h : U4_2_unit_limit) : ∃ γ₁ < (2 : ℝ), ∃ Y : ℝ, ∀ γ ∈ Ioc γ₁ 2, gamma0 < γ →
    boundaryScale γ ^ (-beta γ) ≤ Y := by
  have hg := gamma0_spec.1
  have hx := gamma0_spec.2.2.1
  obtain ⟨hb, hl, -⟩ := h
  set b := boundaryScaleCritical
  have h1 : ∀ᶠ γ in 𝓝[<] (2 : ℝ), b / 2 < boundaryScaleBelow γ := hl.eventually (lt_mem_nhds (by linarith))
  obtain ⟨γ₁, h2, h3⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' (show (0 : ℝ) < 2 by norm_num)).1 h1
  set a := min (b / 2) 1
  have ha : 0 < a := lt_min (by linarith) one_pos
  refine ⟨γ₁, h2, a ^ (-(2 * xi0 / gamma0)), fun γ hγ h0 => ?_⟩
  have hγ0 : 0 < γ := hg.trans h0
  have hle : a ≤ boundaryScale γ := by
    refine (min_le_left _ _).trans ?_
    by_cases h2' : γ = 2
    · rw [boundaryScale, ite_eq_left h2']; linarith
    · rw [boundaryScale, ite_eq_right h2']
      exact (h3 ⟨hγ.1, lt_of_le_of_ne hγ.2 h2'⟩ : b / 2 < boundaryScaleBelow γ).le
  have hβ : beta γ ≤ 2 * xi0 / gamma0 := by unfold beta; gcongr
  exact (Real.rpow_le_rpow_of_nonpos ha hle (neg_nonpos.2 (beta_pos hγ0).le)).trans
    (Real.rpow_le_rpow_of_exponent_ge ha (min_le_right _ _) (neg_le_neg hβ))

/-- The tilt exponent is small near the critical parameter. -/
theorem exponent_small {η : ℝ} (hη : 0 < η) : ∃ γ₁ < (2 : ℝ), ∀ γ ∈ Ioc γ₁ 2, exponent γ ≤ η := by
  have hc : ContinuousAt exponent 2 := by
    have e : exponent = fun γ : ℝ => 2 * (2 / γ + γ / 2 - γ) / γ := rfl
    rw [e]
    fun_prop (disch := norm_num)
  have e : exponent 2 = 0 := by norm_num [exponent, drift, Q, QuantumZipper.Qc]
  have h1 : ∀ᶠ γ in 𝓝 (2 : ℝ), exponent γ < η := hc.eventually (gt_mem_nhds (by rw [e]; exact hη))
  obtain ⟨γ₁, h2, h3⟩ := exists_Ioc_subset_of_mem_nhds h1 ⟨0, by norm_num⟩
  exact ⟨γ₁, h2, fun γ hγ => (h3 hγ : exponent γ < η).le⟩

theorem accessConstant_eq (γ θ : ℝ) (ω : StripNoise) : accessConstant γ θ ω =
    100 * ENNReal.ofReal (boundaryScale γ ^ (-beta γ)) * shapePerimeter γ ω ^ (-((1 - θ) * beta γ)) * occ γ θ ω := by
  rw [accessConstant, neg_mul]; rfl

theorem access_aem {γ θ : ℝ} (h : ∀ k, AEMeasurable (fun h => lateralCoefficient γ θ h k) (gaussField hWin latH)) :
    AEMeasurable (accessConstant γ θ) stripNoiseLaw := by
  have e : accessConstant γ θ = fun ω => 100 * ENNReal.ofReal (boundaryScale γ ^ (-beta γ)) *
      shapePerimeter γ ω ^ (-((1 - θ) * beta γ)) * occ γ θ ω := funext (accessConstant_eq γ θ)
  rw [e]
  exact (((measurable_shapePerimeter γ).pow_const _).const_mul _).aemeasurable.mul (occ_aem h)

/-- **U4.10-moments.** -/
theorem U4_10_moments_of (h1 : CriticalFK.S06.U4_10_slab) (h2 : CriticalFK.S06.U4_10_occupation)
    (h3 : CriticalFK.S04.U4_2_unit_limit) : CriticalFK.S06.U4_10_moments := by
  intro M hM
  have hg := gamma0_spec.1
  have hg2 := gamma0_spec.2.1
  have hx := gamma0_spec.2.2.1
  set p : ℝ := max (2 * M) 1 with hp
  have hp1 : 1 ≤ p := le_max_right _ _
  have hpM : 2 * M ≤ p := le_max_left _ _
  have hp0 : 0 < p := by linarith
  set δ : ℝ := min (1 / 4) (1 / (8 * p * xi0)) with hδd
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ ≤ 1 / 4 := min_le_left _ _
  have hdef : deficit (1 - δ) = δ * xi0 := by unfold deficit; ring
  have hsmall : p * deficit (1 - δ) < 1 / 4 := by
    have h : δ * (8 * p * xi0) ≤ 1 := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    rw [hdef]; nlinarith
  have hθ : (1 - δ) ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  obtain ⟨γa, hγa, -, -, -, -, -, -, hslab⟩ := h1 (1 - δ) hθ
  obtain ⟨Cq, hCq, hlat⟩ := hslab p hp0 hsmall
  obtain ⟨B, hB⟩ := occ_moment (θ := 1 - δ) (by rw [hdef]; positivity) hp1 hCq
  obtain ⟨-, hneg, γc, hγc, c, hc, C', -, hnorm⟩ := h2
  set q : ℝ := 2 * (δ * (2 * xi0 / gamma0) * M) with hq
  obtain ⟨γb, hγb, B', -, hB'⟩ := hneg q (by positivity)
  obtain ⟨γd, hγd, Y, hY⟩ := scale_bound h3
  obtain ⟨γe, hγe, hexp⟩ := exponent_small (η := δ * xi0 * M) (by positivity)
  set G := max γa (max γb (max γc (max γd γe))) with hG
  have hG2 : G < 2 := max_lt hγa.2 (max_lt hγb.2 (max_lt hγc.2 (max_lt hγd hγe)))
  have hGa : γa ≤ G := le_max_left _ _
  have hGb : γb ≤ G := (le_max_left _ _).trans (le_max_right _ _)
  have hGc : γc ≤ G := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hGd : γd ≤ G := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hGe : γe ≤ G := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  set Z : ℝ≥0∞ := (ENNReal.ofReal c)⁻¹ * (100 * ENNReal.ofReal Y) ^ M *
    (3 + ENNReal.ofReal B' + 2 * (ENNReal.ofReal Cq * ENNReal.ofReal B)) with hZ
  have hct : (ENNReal.ofReal c)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hc).ne'
  have hYt : (100 * ENNReal.ofReal Y) ^ M ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hM.le (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top)
  have hZt : Z ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top hct hYt) (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨by simp, ENNReal.ofReal_ne_top⟩, ?_⟩)
    exact ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  refine ⟨1 - δ, ⟨by linarith, by linarith⟩, G, ⟨hγa.1.trans_le hGa, hG2⟩, Z.toReal + 1, by positivity, ?_⟩
  intro γ hγ
  have hγg : gamma0 < γ := (hγa.1.trans_le hGa).trans hγ.1
  have hγ0 : 0 < γ := hg.trans hγg
  have hla := hlat γ ⟨hGa.trans_lt hγ.1, hγ.2⟩
  have haem := access_aem (γ := γ) (θ := 1 - δ) fun k => (hla k).1
  have hspec := accessVersion_of_exists γ (1 - δ)
    ⟨(haem.mono_ac (shape_ac γ)).mk _, (haem.mono_ac (shape_ac γ)).measurable_mk, (haem.mono_ac (shape_ac γ)).ae_eq_mk.symm⟩
  refine ⟨hspec.1, hspec.2, ?_⟩
  have hmom : CriticalFK.S06.moment (shapeLaw γ) (accessVersion γ (1 - δ)) M =
      ∫⁻ ω, accessConstant γ (1 - δ) ω ^ M ∂shapeLaw γ :=
    lintegral_congr_ae (hspec.2.mono fun ω h => by simp only [h])
  rw [hmom]
  refine le_trans ?_ (show Z ≤ ENNReal.ofReal (Z.toReal + 1) by
    conv_lhs => rw [← ENNReal.ofReal_toReal hZt]
    exact ENNReal.ofReal_le_ofReal (by linarith))
  -- the exponents
  set e := exponent γ
  set r : ℝ := δ * beta γ * M with hr
  have he0 : 0 ≤ e := exponent_nonneg hγ0 hγ.2
  have hβ := beta_pos hγ0
  have hβ1 : xi0 ≤ beta γ := by unfold beta; rw [le_div_iff₀ hγ0]; nlinarith [hγ.2]
  have hβ2 : beta γ ≤ 2 * xi0 / gamma0 := by unfold beta; gcongr
  have her : e ≤ r := (hexp γ ⟨hGe.trans_lt hγ.1, hγ.2⟩).trans (by rw [hr]; gcongr)
  have hr0 : 0 ≤ r := by positivity
  have hrq : 2 * r ≤ q := by rw [hr, hq]; gcongr
  have hP := measurable_shapePerimeter γ
  set N := CriticalFK.S06.moment stripNoiseLaw (shapePerimeter γ) e with hN
  have hNc : ENNReal.ofReal c ≤ N := (hnorm γ ⟨hGc.trans_lt hγ.1, hγ.2⟩).1
  have hYle : ENNReal.ofReal (boundaryScale γ ^ (-beta γ)) ≤ ENNReal.ofReal Y :=
    ENNReal.ofReal_le_ofReal (hY γ ⟨hGd.trans_lt hγ.1, hγ.2⟩ hγg)
  have hpt : ∀ ω, shapePerimeter γ ω ^ e / N * accessConstant γ (1 - δ) ω ^ M ≤
      (ENNReal.ofReal c)⁻¹ * (100 * ENNReal.ofReal Y) ^ M *
        (3 + shapePerimeter γ ω ^ (-q) + 2 * occ γ (1 - δ) ω ^ p) := by
    intro ω
    have h5 : accessConstant γ (1 - δ) ω ^ M ≤
        (100 * ENNReal.ofReal Y) ^ M * (shapePerimeter γ ω ^ (-r) * occ γ (1 - δ) ω ^ M) := by
      rw [accessConstant_eq, ENNReal.mul_rpow_of_nonneg _ _ hM.le, ENNReal.mul_rpow_of_nonneg _ _ hM.le,
        ← ENNReal.rpow_mul, mul_assoc, show -((1 - (1 - δ)) * beta γ) * M = -r by rw [hr]; ring]
      gcongr
    calc _ ≤ ((ENNReal.ofReal c)⁻¹ * shapePerimeter γ ω ^ e) *
          ((100 * ENNReal.ofReal Y) ^ M * (shapePerimeter γ ω ^ (-r) * occ γ (1 - δ) ω ^ M)) := by
          rw [ENNReal.div_eq_inv_mul]
          exact mul_le_mul' (mul_le_mul' (ENNReal.inv_le_inv.2 hNc) le_rfl) h5
      _ = (ENNReal.ofReal c)⁻¹ * (100 * ENNReal.ofReal Y) ^ M *
          ((shapePerimeter γ ω ^ e * shapePerimeter γ ω ^ (-r)) * occ γ (1 - δ) ω ^ M) := by ring
      _ ≤ _ := mul_le_mul' le_rfl ((mul_le_mul' (tilt_bound he0 her) le_rfl).trans (split_bound hr0 hrq hM hpM))
  rw [shapeLaw_eq]
  refine (lintegral_withDensity_le_lintegral_mul _ ((hP.pow_const _).div_const _) _).trans ?_
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top hct hYt),
    lintegral_add_left (f := fun ω => 3 + shapePerimeter γ ω ^ (-q)) (measurable_const.add (hP.pow_const _)),
    lintegral_add_left (f := fun _ => 3) measurable_const,
    lintegral_const, measure_univ, mul_one, lintegral_const_mul' _ _ (by simp)]
  refine mul_le_mul' le_rfl (add_le_add (add_le_add le_rfl ?_) (mul_le_mul' le_rfl ?_))
  · exact hB' γ ⟨hGb.trans_lt hγ.1, hγ.2⟩
  · exact hB γ hγg hγ.2 hla

/-- **P4.10**, from E4.1 and the moments of its constant. -/
theorem P4_10_of (h1 : CriticalFK.S06.E4_1) (h2 : CriticalFK.S06.U4_10_moments) : CriticalFK.S06.P4_10 := by
  intro M hM
  obtain ⟨θ, hθ, γa, hγa, C, hC, hm⟩ := h2 M hM
  have hθ' : θ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hθ.1], hθ.2⟩
  obtain ⟨γb, hγb, he⟩ := h1 θ hθ'
  refine ⟨θ, hθ', max γa γb, ⟨hγa.1.trans_le (le_max_left _ _), max_lt hγa.2 hγb.2⟩, C, hC, fun γ => accessVersion γ θ,
    fun γ hγ => ?_, fun γ hγ s hs hs0 => ?_⟩
  · have h := hm γ ⟨(le_max_left _ _).trans_lt hγ.1, hγ.2⟩
    exact ⟨h.1, h.2.2⟩
  · have h := hm γ ⟨(le_max_left _ _).trans_lt hγ.1, hγ.2⟩
    filter_upwards [h.2.1, he γ ⟨(le_max_right _ _).trans_lt hγ.1, hγ.2⟩ s hs hs0] with ω h3 h4
    rw [h3]; exact h4

end CriticalFK.P130
