import CriticalFK.P619Length
import CriticalFK.P619Cut

/-! P619: `S49.E4_length` and `S49.E4_bound`, from `S49.E3_transfer` and `S49.E4_chain`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P619
open S49 S08 S01

theorem ofReal_rpow_le (x : ℝ≥0∞) (p : ℝ) : ENNReal.ofReal (x.toReal ^ p) ≤ x ^ p := by
  rw [ENNReal.toReal_rpow]; exact ENNReal.ofReal_toReal_le

theorem fst_int [IsProbabilityMeasure (chainShapeLaw whole)] {f : ShapeSample → ℝ≥0∞} (hf : Measurable f) : ∫⁻ x : Smp, f x.1 ∂plaw = ∫⁻ ω, f ω ∂shapeLaw :=
  (measurePreserving_fst (μ := shapeLaw) (ν := chainShapeLaw whole)).lintegral_comp hf

/-- **A small moment of the lateral length**, the same at all heights. -/
theorem lateral_moment (hE : E3_transfer) (hC : E4_chain) : ∃ p₀ > (0 : ℝ), ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ t : ℝ,
    ∫⁻ x, ENNReal.ofReal (lateralLen t x ^ p₀) ∂plaw ≤ C := by
  have := hC.1
  have hP : IsProbabilityMeasure plaw := by unfold plaw palmShapeInput; infer_instance
  obtain ⟨G, mG, hG, hG1⟩ := exists_good hE hC
  obtain ⟨s, hs, t₀, hfin⟩ := seam_finite hE hC
  obtain ⟨s₁, hs1, -, hA⟩ := total_moment
  obtain ⟨κ₀, hκ, HO⟩ := osc_wide hC
  obtain ⟨M, hM, HO⟩ := HO ⌈|t₀|⌉₊
  set p := min κ₀ (min s₁ s) with hp
  have hp0 : 0 < p := by positivity
  have hp1 : p ≤ κ₀ := min_le_left _ _
  have hp2 : p ≤ s₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hp3 : p ≤ s := (min_le_right _ _).trans (min_le_right _ _)
  have mT : Measurable fun ω => criticalTotal ω := measurable_cylS MeasurableSet.univ
  have h1 : ∫⁻ x, ENNReal.ofReal (lateralLen t₀ x ^ p) ∂plaw < ⊤ := by
    have hAx : ∀ᵐ x : Smp ∂plaw, 0 < criticalTotal x.1 ∧ criticalTotal x.1 < ⊤ :=
      (measurePreserving_fst (μ := shapeLaw) (ν := chainShapeLaw whole)).quasiMeasurePreserving.ae ae_total
    have hb : ∀ᵐ x : Smp ∂plaw, ENNReal.ofReal (lateralLen t₀ x ^ p) ≤
        (1 + criticalTotal x.1 ^ s₁) + (osc (10 * (4 * p / 10)) 0 (wide ⌈|t₀|⌉₊ x.2) x.1 + (1 + ENNReal.ofReal (seamLen t₀ x ^ (4 * s)))) := by
      filter_upwards [length_compare hE hC t₀, ae_starts, hAx, ae_shape hC.2.2.2.1] with x hx hω hA0 hw
      have hAp : 0 < (criticalTotal x.1).toReal := ENNReal.toReal_pos hA0.1.ne' hA0.2.ne
      obtain ⟨u, hu, hue⟩ := extreme_mem hω hw.1 t₀ true
      set A := (criticalTotal x.1).toReal
      have h2 : lateralLen t₀ x ≤ A ^ (1 / 2 : ℝ) * (Real.exp (radialDeficit 0 x.1 u) * seamLen t₀ x) := by
        have h3 := hx.1
        rw [total_eq, ← hue] at h3
        have e1 : A ^ (1 / 2 : ℝ) * A ^ (-(1 / 2) : ℝ) = 1 := by rw [← Real.rpow_add hAp]; norm_num
        have e2 : Real.exp (radialDeficit 0 x.1 u) * Real.exp (-radialDeficit 0 x.1 u) = 1 := by rw [← Real.exp_add]; simp
        calc lateralLen t₀ x = (A ^ (1 / 2 : ℝ) * A ^ (-(1 / 2) : ℝ)) * (Real.exp (radialDeficit 0 x.1 u) * Real.exp (-radialDeficit 0 x.1 u)) * lateralLen t₀ x := by
              rw [e1, e2]; ring
          _ = A ^ (1 / 2 : ℝ) * (Real.exp (radialDeficit 0 x.1 u) * (lateralLen t₀ x * A ^ (-(1 / 2) : ℝ) * Real.exp (-radialDeficit 0 x.1 u))) := by ring
          _ ≤ _ := by gcongr
      have h4 : ENNReal.ofReal (lateralLen t₀ x ^ p) ≤ (ENNReal.ofReal (A ^ (1 / 2 : ℝ)) * (ENNReal.ofReal (Real.exp (radialDeficit 0 x.1 u)) * ENNReal.ofReal (seamLen t₀ x))) ^ p := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_nonneg (lateral_nonneg t₀ x) hp0.le]
        exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal h2) hp0.le
      refine h4.trans ((mul_rpow_split _ _ hp0.le).trans (add_le_add ?_ ((mul_rpow_split _ _ (by positivity)).trans (add_le_add ?_ ?_))))
      · rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← Real.rpow_mul hAp.le, show (1 / 2 : ℝ) * (2 * p) = p by ring]
        exact (ofReal_rpow_le _ _).trans (rpow_le_one_add _ hp0.le hp2)
      · rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
        have hu2 : |u| ≤ (wide ⌈|t₀|⌉₊ x.2 : ℕ) := by
          have h5 := span_le_wide ⌈|t₀|⌉₊ x.2
          have h6 := Nat.le_ceil |t₀|
          rw [abs_le]; constructor <;> linarith [hu.1, hu.2, neg_abs_le t₀, le_abs_self t₀]
        refine le_trans (le_of_eq ?_) (radial_osc (a := 10 * (4 * p / 10)) (by positivity) hω hu2)
        congr 2; ring
      · rw [← ENNReal.ofReal_rpow_of_nonneg (seam_nonneg t₀ x) (by positivity)]
        exact rpow_le_one_add _ (by positivity) (by linarith)
    refine (lintegral_mono_ae hb).trans_lt ?_
    have m1 : Measurable fun x : Smp => 1 + criticalTotal x.1 ^ s₁ := ((mT.comp measurable_fst).pow_const _).const_add 1
    rw [lintegral_add_left m1, lintegral_add_left (measurable_osc_wide _ _ _), lintegral_add_left measurable_const, lintegral_add_left measurable_const,
      lintegral_const, measure_univ, one_mul, fst_int (mT.pow_const s₁)]
    refine ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, hA⟩, ENNReal.add_lt_top.2 ⟨?_, ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, hfin⟩⟩⟩
    exact (HO (4 * p / 10) (by positivity) (by linarith) 0).trans_lt hM
  refine ⟨p, hp0, _, h1, fun t => le_of_eq ?_⟩
  have key : ∀ t, ∫⁻ x, ENNReal.ofReal (lateralLen t x ^ p) ∂plaw = ∫⁻ y : ℝ × ℝ, ENNReal.ofReal (y.1 ^ p) ∂plaw.map (fun x => (lateralLen 0 x, x.2.2.1)) := fun t => by
    rw [← lateral_stat hC mG hG hG1 t, lintegral_map' (by fun_prop) ((lateral_ae hC mG hG hG1 t).prodMk measurable_snd.snd.fst.aemeasurable)]
  rw [key t, key t₀]

/-- **E4, length.** -/
theorem E4_length_of (hE : S49.E3_transfer) (hC : S49.E4_chain) : S49.E4_length := by
  have := hC.1
  obtain ⟨G, mG, hG, hG1⟩ := exists_good hE hC
  refine ⟨fun q hq => ?_, fun t => ⟨lateral_ae hC mG hG hG1 t, seam_ae hC mG hG hG1 t, ?_⟩, lateral_moment hE hC, lateral_stat hC mG hG hG1, lateral_indep hC mG hG hG1, length_compare hE hC⟩
  · refine lt_of_le_of_lt (lintegral_mono fun ω => ?_) (total_neg hq)
    rw [total_eq]; exact ofReal_rpow_le _ _
  · have hA : ∀ᵐ x : Smp ∂plaw, 0 < criticalTotal x.1 ∧ criticalTotal x.1 < ⊤ :=
      (measurePreserving_fst (μ := shapeLaw) (ν := chainShapeLaw whole)).quasiMeasurePreserving.ae ae_total
    filter_upwards [ae_lat hE hC t, hA] with x hx hAx
    exact ⟨ENNReal.toReal_pos hx.1.ne' hx.2.ne, by rw [total_eq]; exact ENNReal.toReal_pos hAx.1.ne' hAx.2.ne⟩

/-- The bound from the statement on the length. -/
theorem bound_of_length (hL : S49.E4_length) (hC : S49.E4_chain) : S49.E4_bound := by
  have := hC.1
  have hP : IsProbabilityMeasure plaw := by unfold plaw palmShapeInput; infer_instance
  obtain ⟨-, hm, ⟨p₀, hp0, C, hCt, hmom⟩, -, -, hcmp⟩ := hL
  obtain ⟨κ₀, hκ, HD⟩ := decay hC
  obtain ⟨M, hM, HD⟩ := HD 0
  have mT : Measurable fun ω => criticalTotal ω := measurable_cylS MeasurableSet.univ
  set N : ℝ≥0∞ := (1 + C) + (1 + ∫⁻ ω, criticalTotal ω ^ (-1 : ℝ) ∂shapeLaw)
  have hN : N < ⊤ := ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, hCt⟩, ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, total_neg one_pos⟩⟩
  have hMN : (M + N) ^ (1 / 5 : ℝ) < ⊤ := ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ENNReal.add_lt_top.2 ⟨hM, hN⟩).ne
  set D := ((M + N) ^ (1 / 5 : ℝ)).toReal
  have hD : 0 ≤ D := ENNReal.toReal_nonneg
  refine ⟨5 / 4, min κ₀ (min (p₀ / 20) (1 / 10)), 216 * (D + 1), by norm_num, by norm_num, by positivity, by positivity, fun p hp T => ?_⟩
  have hp1 : p ≤ κ₀ := hp.2.trans (min_le_left _ _)
  have hp2 : p ≤ p₀ / 20 := hp.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hp3 : p ≤ 1 / 10 := hp.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hpp : 0 < p := hp.1
  set t := T / p ^ 2
  have hA : ∀ᵐ x : Smp ∂plaw, 0 < criticalTotal x.1 ∧ criticalTotal x.1 < ⊤ :=
    (measurePreserving_fst (μ := shapeLaw) (ν := chainShapeLaw whole)).quasiMeasurePreserving.ae ae_total
  set Z : Smp → ℝ≥0∞ := fun x => ENNReal.ofReal (lateralLen t x) ^ p * criticalTotal x.1 ^ (-(p / 2))
  have mZ : AEMeasurable Z plaw := ((hm t).1.ennreal_ofReal.pow_const p).mul ((mT.comp measurable_fst).pow_const _).aemeasurable
  have h1 : seamMoment p t ≤ ∫⁻ x, dip p t 0 x * Z x ∂plaw := by
    refine lintegral_mono_ae ?_
    filter_upwards [hcmp t, ae_starts, hA, ae_shape hC.2.2.2.1] with x hx hω hAx hw
    have hAp : 0 < (criticalTotal x.1).toReal := ENNReal.toReal_pos hAx.1.ne' hAx.2.ne
    obtain ⟨u, hu, hue⟩ := extreme_mem hω hw.1 t false
    have h3 : seamLen t x ≤ lateralLen t x * totalCylinderArea 2 x.1 ^ (-(1 / 2 : ℝ)) * Real.exp (-radialExtreme false 2 t x.2.2.1 x.1) := hx.2
    rw [total_eq, ← hue] at h3
    have hL0 := lateral_nonneg t x
    have hu2 : u ∈ Icc (t - wide 0 x.2) (t + wide 0 x.2) := by
      have h5 := span_le_wide 0 x.2
      push_cast at h5
      exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    calc ENNReal.ofReal (seamLen t x ^ p)
        ≤ ENNReal.ofReal ((lateralLen t x * (criticalTotal x.1).toReal ^ (-(1 / 2 : ℝ)) * Real.exp (-radialDeficit 0 x.1 u)) ^ p) :=
          ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (seam_nonneg t x) h3 hpp.le)
      _ = ENNReal.ofReal (Real.exp (-p * radialDeficit 0 x.1 u)) * (ENNReal.ofReal (lateralLen t x) ^ p * ENNReal.ofReal ((criticalTotal x.1).toReal ^ (-(p / 2)))) := by
          rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, Real.mul_rpow hL0 (by positivity), ← Real.rpow_mul hAp.le, ← Real.exp_mul,
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_nonneg hL0 hpp.le,
            show -(1 / 2 : ℝ) * p = -(p / 2) by ring, show -radialDeficit 0 x.1 u * p = -p * radialDeficit 0 x.1 u by ring]
          ring
      _ ≤ _ := mul_le_mul' (dip_spec hpp.le t 0 hω hu2) (mul_le_mul_right (ofReal_rpow_le _ _) _)
  have h2 : ∫⁻ x, Z x ^ (10 : ℝ) ∂plaw ≤ N := by
    have mi : Measurable fun ω => criticalTotal ω ^ (-1 : ℝ) := mT.pow_const _
    have ml : AEMeasurable (fun x => ENNReal.ofReal (lateralLen t x ^ p₀)) plaw := ((hm t).1.pow_const p₀).ennreal_ofReal
    calc _ ≤ ∫⁻ x : Smp, (1 + ENNReal.ofReal (lateralLen t x ^ p₀)) + (1 + criticalTotal x.1 ^ (-1 : ℝ)) ∂plaw := by
          refine lintegral_mono fun x => (mul_rpow_split _ _ (by norm_num)).trans ?_
          rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.ofReal_rpow_of_nonneg (lateral_nonneg t x) hp0.le]
          refine add_le_add (rpow_le_one_add _ (by positivity) (by linarith)) ?_
          rw [show -(p / 2) * (2 * 10) = -1 * (10 * p) by ring, ENNReal.rpow_mul]
          refine (rpow_le_one_add _ (by positivity) (show 10 * p ≤ 1 by linarith)).trans (le_of_eq ?_)
          rw [ENNReal.rpow_one]
      _ = (1 + ∫⁻ x, ENNReal.ofReal (lateralLen t x ^ p₀) ∂plaw) + (1 + ∫⁻ ω, criticalTotal ω ^ (-1 : ℝ) ∂shapeLaw) := by
          rw [lintegral_add_left' (ml.const_add 1), lintegral_add_left measurable_const, lintegral_add_left measurable_const, lintegral_const, measure_univ, one_mul,
            fst_int mi]
      _ ≤ N := add_le_add (add_le_add le_rfl (hmom t)) le_rfl
  refine h1.trans ((HD p hpp hp1 t Z mZ).trans ?_)
  have h4 : p ^ 2 * |t| = |T| := by
    have : 0 < p ^ 2 := by positivity
    rw [abs_div, abs_of_pos this, mul_div_cancel₀ _ this.ne']
  rw [h4, show (-3 / (2 * (5 / 4)) : ℝ) = -(6 / 5) by norm_num]
  have hT : (0 : ℝ) ≤ (1 + |T|) ^ (-(6 / 5) : ℝ) := by positivity
  calc _ ≤ ENNReal.ofReal (216 * (1 + |T|) ^ (-(6 / 5) : ℝ)) * (M + N) ^ (1 / 5 : ℝ) := by gcongr
    _ = ENNReal.ofReal (216 * (1 + |T|) ^ (-(6 / 5) : ℝ) * D) := by
        conv_rhs => rw [ENNReal.ofReal_mul (by positivity)]
        rw [ENNReal.ofReal_toReal hMN.ne]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith)

/-- **E4, bound.** -/
theorem E4_bound_of (hE : S49.E3_transfer) (hC : S49.E4_chain) : S49.E4_bound := bound_of_length (E4_length_of hE hC) hC

#print axioms E4_length_of
#print axioms E4_bound_of

end CriticalFK.P619
