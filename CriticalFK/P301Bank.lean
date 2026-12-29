import CriticalFK.P301Test
import IGBlueprint.Lib.N10_7OneBank

/-! Step 4 of `FreeStrands`, end: the strip test at one bank and its cost. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Metric IGBlueprint
open scoped ENNReal

namespace CriticalFK.P301

/-- The function of the test. -/
def testF (g : ℂ → ℝ) (η N : ℝ) (σ : Side) (w : ℂ) : ℝ := cut σ N w * g (shrink η w)

theorem dens_testF {g : ℂ → ℝ} (hg : ContDiffOn ℝ 1 g Sopen) (h01 : ∀ w, 0 ≤ g w ∧ g w ≤ 1)
    {D : ℝ} (hD : 0 < D) (hl : ∀ a b, |prof a - prof b| ≤ D * |a - b|)
    {η : ℝ} (h0 : 0 < η) (h1 : η ≤ Real.pi / 4) (N : ℝ) (σ : Side) {w : ℂ} (hw : w ∈ Sopen) :
    dens (testF g η N σ) w ≤
      ENNReal.ofReal (18 * D ^ 2) * ENNReal.ofReal (g (shrink η w) ^ 2) +
        2 * dens g (shrink η w) := by
  have hS : shrink η w ∈ Sopen := shrink_maps h0 h1 (strip_sub hw)
  have hgd : HasFDerivAt g (fderiv ℝ g (shrink η w)) (shrink η w) :=
    ((hg.contDiffAt (isOpen_strip.mem_nhds hS)).differentiableAt one_ne_zero).hasFDerivAt
  have hcomp := hgd.comp w (hasFDerivAt_shrink η w)
  have hcut : HasFDerivAt (cut σ N) (fderiv ℝ (cut σ N) w) w :=
    ((contDiff_cut σ N).differentiable one_ne_zero w).hasFDerivAt
  have hf := (hcut.mul hcomp).fderiv
  have hn : ‖fderiv ℝ (testF g η N σ) w‖ ≤
      ‖fderiv ℝ g (shrink η w)‖ + g (shrink η w) * (3 * D) := by
    have e : fderiv ℝ (testF g η N σ) w = cut σ N w • (fderiv ℝ g (shrink η w)).comp (shrinkL η) +
        g (shrink η w) • fderiv ℝ (cut σ N) w := hf
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_of_nonneg (cut_mem σ N w).1]
      refine (mul_le_of_le_one_left (norm_nonneg _) (cut_mem σ N w).2).trans ?_
      exact ((fderiv ℝ g (shrink η w)).opNorm_comp_le _).trans
        (mul_le_of_le_one_right (norm_nonneg _) (norm_shrinkL_le h0 h1))
    · rw [norm_smul, Real.norm_of_nonneg (h01 _).1]
      exact mul_le_mul_of_nonneg_left (norm_fderiv_cut hD hl σ N w) (h01 _).1
  have hsq : ‖fderiv ℝ (testF g η N σ) w‖ ^ 2 ≤
      18 * D ^ 2 * g (shrink η w) ^ 2 + 2 * ‖fderiv ℝ g (shrink η w)‖ ^ 2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans ?_
    nlinarith [sq_nonneg (‖fderiv ℝ g (shrink η w)‖ - g (shrink η w) * (3 * D))]
  unfold dens
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal hsq

theorem energy_testF {g : ℂ → ℝ} (hg : ContDiffOn ℝ 1 g Sopen) (h01 : ∀ w, 0 ≤ g w ∧ g w ≤ 1)
    (hz : Vanish g) {e : ℝ} (hE : ∫⁻ w in Sopen, dens g w ≤ ENNReal.ofReal e)
    {D : ℝ} (hD : 0 < D) (hl : ∀ a b, |prof a - prof b| ≤ D * |a - b|)
    {η : ℝ} (h0 : 0 < η) (h1 : η ≤ Real.pi / 4) (N : ℝ) (σ : Side) :
    ∫⁻ w in Sopen, dens (testF g η N σ) w ≤
      ENNReal.ofReal ((36 * D ^ 2 * Real.pi ^ 2 + 4) * e) := by
  classical
  have hm1 : Measurable (Sopen.indicator fun w => ENNReal.ofReal (g w ^ 2)) := by
    have h1 : ContinuousOn (fun w => ENNReal.ofReal (g w ^ 2)) Sopen :=
      ENNReal.continuous_ofReal.comp_continuousOn (hg.continuousOn.pow 2)
    have := h1.measurable_piecewise (g := fun _ => (0 : ℝ≥0∞)) continuousOn_const
      isOpen_strip.measurableSet
    exact (piecewise_eq_indicator (s := Sopen) (f := fun w => ENNReal.ofReal (g w ^ 2))) ▸ this
  have hm2 : Measurable (Sopen.indicator (dens g)) :=
    (measurable_dens g).indicator isOpen_strip.measurableSet
  have hm3 : Measurable fun w => 2 * dens g (shrink η w) :=
    ((measurable_dens g).comp (contDiff_shrink η).continuous.measurable).const_mul 2
  calc ∫⁻ w in Sopen, dens (testF g η N σ) w
      ≤ ∫⁻ w in Sopen, (ENNReal.ofReal (18 * D ^ 2) * ENNReal.ofReal (g (shrink η w) ^ 2) +
        2 * dens g (shrink η w)) :=
        setLIntegral_mono' isOpen_strip.measurableSet
          fun w hw => dens_testF hg h01 hD hl h0 h1 N σ hw
    _ = ENNReal.ofReal (18 * D ^ 2) * (∫⁻ w in Sopen, ENNReal.ofReal (g (shrink η w) ^ 2)) +
        2 * (∫⁻ w in Sopen, dens g (shrink η w)) := by
        rw [lintegral_add_right _ hm3, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
    _ ≤ ENNReal.ofReal (18 * D ^ 2) * (2 * ∫⁻ w in Sopen, ENNReal.ofReal (g w ^ 2)) +
        2 * (2 * ∫⁻ w in Sopen, dens g w) := by
        gcongr
        · exact lintegral_shrink h0 h1 (ψ := fun w => ENNReal.ofReal (g w ^ 2)) hm1
        · exact lintegral_shrink h0 h1 hm2
    _ ≤ ENNReal.ofReal (18 * D ^ 2) * (2 * (ENNReal.ofReal (Real.pi ^ 2) * ENNReal.ofReal e)) +
        2 * (2 * ENNReal.ofReal e) := by
        gcongr
        exact (poincare hg hz).trans (by gcongr)
    _ = ENNReal.ofReal ((36 * D ^ 2 * Real.pi ^ 2 + 4) * e) := by
        have e1 : ENNReal.ofReal ((36 * D ^ 2 * Real.pi ^ 2 + 4) * e) =
            (ENNReal.ofReal (18 * D ^ 2) * (2 * ENNReal.ofReal (Real.pi ^ 2)) + 2 * 2) *
              ENNReal.ofReal e := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) (by norm_num),
            show 36 * D ^ 2 * Real.pi ^ 2 = 18 * D ^ 2 * (2 * Real.pi ^ 2) by ring,
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (p := 2) (by norm_num),
            show (4 : ℝ) = 2 * 2 by norm_num, ENNReal.ofReal_mul (p := 2) (by norm_num),
            ENNReal.ofReal_ofNat]
        rw [e1]
        ring

/-- The compact set of the test. -/
def testK (g : ℂ → ℝ) (η N : ℝ) (σ : Side) : Set ℂ :=
  {w ∈ Sclosed | |w.re| ≤ N ∧ bdist σ w.im ≤ 1 ∧ g (shrink η w) = 1}

theorem isCompact_testK {g : ℂ → ℝ} (hg : ContinuousOn g Sopen) {η : ℝ} (h0 : 0 < η)
    (h1 : η ≤ Real.pi / 4) (N : ℝ) (σ : Side) : IsCompact (testK g η N σ) := by
  have hbox : IsCompact (Icc (-N) N ×ℂ Icc 0 Real.pi) := isCompact_Icc.reProdIm isCompact_Icc
  have hc : IsClosed (Sclosed ∩ (fun w => g (shrink η w)) ⁻¹' {1}) :=
    (hg.comp (contDiff_shrink η).continuous.continuousOn (shrink_maps h0 h1)).preimage_isClosed_of_isClosed
      Lib.N10_7OneBank.isClosed_Sclosed isClosed_singleton
  have hc1 : IsClosed {w : ℂ | |w.re| ≤ N} := isClosed_le Complex.continuous_re.abs continuous_const
  have hc2 : IsClosed {w : ℂ | bdist σ w.im ≤ 1} :=
    isClosed_le ((contDiff_bdist σ).continuous.comp Complex.continuous_im) continuous_const
  have e : testK g η N σ = (Sclosed ∩ (fun w => g (shrink η w)) ⁻¹' {1}) ∩
      ({w : ℂ | |w.re| ≤ N} ∩ {w : ℂ | bdist σ w.im ≤ 1}) := by
    ext w
    constructor
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨h1, h4⟩, h2, h3⟩
    · rintro ⟨⟨h1, h4⟩, h2, h3⟩; exact ⟨h1, h2, h3, h4⟩
  refine hbox.of_isClosed_subset (e ▸ hc.inter (hc1.inter hc2)) fun w hw => ?_
  exact ⟨abs_le.1 hw.2.1, hw.1⟩

/-- **The test at one bank.** -/
theorem exists_tests : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ {g : ℂ → ℝ}, ContDiffOn ℝ 1 g Sopen →
    (∀ w, 0 ≤ g w ∧ g w ≤ 1) → Vanish g → ∀ {e : ℝ}, 0 ≤ e →
    ∫⁻ w in Sopen, dens g w ≤ ENNReal.ofReal e →
    ∀ {η : ℝ}, 0 < η → η ≤ Real.pi / 4 → ∀ (N : ℝ) (σ : Side),
    ∃ T : StripTest, T.valid ∧ T.cost = C₁ * e ∧
      ∀ C ⊆ testK g η N σ, IsPreconnected C → (∃ y ∈ C, y.im = bankCoord σ) → C ⊆ T.area := by
  obtain ⟨D, hD, hl⟩ := prof_lip
  refine ⟨36 * D ^ 2 * Real.pi ^ 2 + 4, by positivity, ?_⟩
  intro g hg h01 hz e he hE η h0 h1 N σ
  have hK := isCompact_testK hg.continuousOn h0 h1 N σ
  have hB : IsClosed {w : ℂ | w.im = bankCoord σ} :=
    isClosed_eq Complex.continuous_im continuous_const
  have hcost : 0 ≤ (36 * D ^ 2 * Real.pi ^ 2 + 4) * e := by positivity
  have hone : ∀ w ∈ testK g η N σ, testF g η N σ w = 1 := by
    rintro w ⟨-, h2, h3, h4⟩
    have h5 := abs_le.1 h2
    rw [testF, h4, cut, prof_one h3, prof_one (by linarith), prof_one (by linarith)]
    norm_num
  refine ⟨⟨joined (testK g η N σ) {w | w.im = bankCoord σ}, univ, testF g η N σ,
    (36 * D ^ 2 * Real.pi ^ 2 + 4) * e, σ⟩, ⟨isOpen_univ, fun w hw => hw.1.1,
    isClosed_joined hK hB, ?_, fun w hw => hone w hw.1, ?_, fun w _ hw => (hw (mem_univ w)).elim,
    ⟨N + 2, ?_⟩, fun w hw => ?_, hcost, ?_⟩, rfl, ?_⟩
  · exact (contDiff_cut σ N).continuous.continuousOn.mul
      (hg.continuousOn.comp (contDiff_shrink η).continuous.continuousOn (shrink_maps h0 h1))
  · intro w _ hw
    have hw' : w.im = bankCoord σ.opp := hw
    have h2 : bdist σ w.im = Real.pi := by
      rw [hw']
      cases σ <;> simp [bdist, bankCoord, Side.select, Side.opp]
    show cut σ N w * _ = 0
    rw [cut, h2, prof_zero (by linarith [Real.pi_gt_three]), zero_mul, zero_mul]
  · intro w _ hw
    show cut σ N w * _ = 0
    rw [cut]
    rcases lt_abs.1 hw with h | h
    · rw [prof_zero (show 2 ≤ w.re - N by linarith)]; simp
    · rw [prof_zero (show 2 ≤ -w.re - N by linarith)]; simp
  · obtain ⟨y, hy, hyb, hyc⟩ := joined_joins hw
    exact ⟨y, hy, hyb, hyc⟩
  · refine Lib.N10_7Fin.energy_of_le ?_ hcost (energy_testF hg h01 hz hE hD hl h0 h1 N σ)
    exact (contDiff_cut σ N).contDiffOn.mul
      (hg.comp (contDiff_shrink η).contDiffOn fun w hw => shrink_maps h0 h1 (strip_sub hw))
  · rintro C hCK hC ⟨y, hy, hyb⟩ w hw
    exact mem_joined hC hCK hw hy hyb

end CriticalFK.P301
