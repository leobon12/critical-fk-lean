import CriticalFK.P301Test

/-! Steps 3 and 5 of `FreeStrands`, deterministic part: a far end is joined to one of the two banks inside `{g = 1}`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Metric IGBlueprint
open scoped ENNReal

namespace CriticalFK.P301

/-- A point where `g = 1`, with image in the target `D`, lies in a small connected subset of `{g = 1}` which reaches
distance `η` from one of the banks. -/
theorem far_reaches {G : ℂ → ℂ} {g : ℂ → ℝ} (hG : DifferentiableOn ℂ G Sopen) (hGi : InjOn G Sopen)
    (hg : ContDiffOn ℝ 1 g Sopen) (h01 : ∀ w, 0 ≤ g w ∧ g w ≤ 1) (hz : Vanish g)
    (hE : ∫⁻ w in Sopen, dens g w ≤ ENNReal.ofReal (1 / 100)) {D : Set ℂ} (hD : IsPreconnected D)
    (hDB : ∀ B ⊆ Sopen, IsCompact B → ¬ D ⊆ G '' B)
    (hfr : ∀ u ∈ Sopen, 1 / 2 < g u → g u < 1 → G u ∉ D)
    {w₀ : ℂ} (h1 : g w₀ = 1) (hwD : G w₀ ∈ D) {η : ℝ} (hη : 0 < η) (hη4 : η ≤ 1 / 4)
    (hlo : η < w₀.im) (hhi : w₀.im < Real.pi - η) :
    ∃ C : Set ℂ, IsPreconnected C ∧ w₀ ∈ C ∧
      (∀ w ∈ C, g w = 1 ∧ w.im ∈ Icc η (Real.pi - η) ∧ |w.re - w₀.re| < 1) ∧
      ∃ σ : Side, (∀ w ∈ C, bdist σ w.im ≤ 1 / 2) ∧ ∃ y ∈ C, bdist σ y.im = η := by
  let B : Set ℂ := Icc (w₀.re - 1) (w₀.re + 1) ×ℂ Icc η (Real.pi - η)
  have hB : IsCompact B := isCompact_Icc.reProdIm isCompact_Icc
  have hBS : B ⊆ Sopen := fun w hw =>
    ⟨hη.trans_le hw.2.1, hw.2.2.trans_lt (by linarith)⟩
  have hBi : Ioo (w₀.re - 1) (w₀.re + 1) ×ℂ Ioo η (Real.pi - η) ⊆ interior B :=
    interior_maximal (fun w hw => ⟨Ioo_subset_Icc_self hw.1, Ioo_subset_Icc_self hw.2⟩)
      (isOpen_Ioo.reProdIm isOpen_Ioo)
  have hw₀ : w₀ ∈ interior B := hBi ⟨⟨by linarith, by linarith⟩, hlo, hhi⟩
  let C := connectedComponentIn (B ∩ {u | g u = 1}) w₀
  have hCB : C ⊆ B ∩ {u | g u = 1} := connectedComponentIn_subset _ _
  have hC : IsPreconnected C := isPreconnected_connectedComponentIn
  have hwC : w₀ ∈ C := mem_connectedComponentIn ⟨interior_subset hw₀, h1⟩
  have hCS : C ⊆ Sopen := fun w hw => hBS (hCB hw).1
  have hC1 : ∀ w ∈ C, g w = 1 := fun w hw => (hCB hw).2
  have hwid : ∀ w ∈ C, |w.re - w₀.re| < 1 := fun w hw => abs_lt.2
    ⟨by linarith [small_width hg hz hE hC hCS hC1 hw hwC],
      small_width hg hz hE hC hCS hC1 hwC hw⟩
  obtain ⟨y, hyC, hyf⟩ := reaches_edge isOpen_strip hG hGi hg.continuousOn (fun u _ => (h01 u).2) hB
    hBS hw₀ h1 hD hwD (hDB B hBS hB) hfr
  have hyB : y ∈ B := (hCB hyC).1
  have hyim : y.im = η ∨ y.im = Real.pi - η := by
    by_contra hcon
    push Not at hcon
    have h2 := abs_lt.1 (hwid y hyC)
    exact hyf.2 (hBi ⟨⟨by linarith, by linarith⟩, lt_of_le_of_ne hyB.2.1 (Ne.symm hcon.1),
      lt_of_le_of_ne hyB.2.2 hcon.2⟩)
  refine ⟨C, hC, hwC, fun w hw => ⟨hC1 w hw, (hCB hw).1.2, hwid w hw⟩, ?_⟩
  rcases hyim with h | h
  · have hb : ∀ t, bdist .right t = t := fun t => by simp [bdist, Side.select]
    refine ⟨.right, fun w hw => ?_, y, hyC, by rw [hb, h]⟩
    rw [hb]
    linarith [small_height hg hz hE hC hCS hC1 hyC hw]
  · have hb : ∀ t, bdist .left t = Real.pi - t := fun t => by simp [bdist, Side.select]
    refine ⟨.left, fun w hw => ?_, y, hyC, by rw [hb, h]; ring⟩
    rw [hb]
    linarith [small_height hg hz hE hC hCS hC1 hw hyC]

/-- The inverse of `shrink`. -/
def grow (η : ℝ) (w : ℂ) : ℂ := ⟨w.re, (w.im - η) / (1 - 2 * η / Real.pi)⟩

theorem continuous_grow (η : ℝ) : Continuous (grow η) := by
  have h : grow η = fun w => (w.re : ℂ) + (((w.im - η) / (1 - 2 * η / Real.pi) : ℝ) : ℂ) * Complex.I :=
    funext fun w => Complex.mk_eq_add_mul_I _ _
  rw [h]
  fun_prop

theorem shrink_grow {η : ℝ} (h0 : 0 < η) (h1 : η ≤ Real.pi / 4) (w : ℂ) : shrink η (grow η w) = w := by
  have hc : 1 - 2 * η / Real.pi ≠ 0 := by linarith [(factor_mem h0 h1).1]
  apply Complex.ext
  · rfl
  · show η + (1 - 2 * η / Real.pi) * ((w.im - η) / (1 - 2 * η / Real.pi)) = w.im
    rw [mul_div_cancel₀ _ hc]; ring

theorem grow_shrink {η : ℝ} (h0 : 0 < η) (h1 : η ≤ Real.pi / 4) (w : ℂ) : grow η (shrink η w) = w := by
  have hc : 1 - 2 * η / Real.pi ≠ 0 := by linarith [(factor_mem h0 h1).1]
  apply Complex.ext
  · rfl
  · show (η + (1 - 2 * η / Real.pi) * w.im - η) / (1 - 2 * η / Real.pi) = w.im
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hc]

theorem bdist_grow {η : ℝ} (h0 : 0 < η) (h1 : η ≤ Real.pi / 4) (σ : Side) (w : ℂ) :
    bdist σ (grow η w).im = (bdist σ w.im - η) / (1 - 2 * η / Real.pi) := by
  have hc : 1 - 2 * η / Real.pi ≠ 0 := by linarith [(factor_mem h0 h1).1]
  have hpi := Real.pi_ne_zero
  have e : (1 - 2 * η / Real.pi) * Real.pi = Real.pi - 2 * η := by field_simp
  cases σ
  · have hb : ∀ t, bdist .left t = Real.pi - t := fun t => by simp [bdist, Side.select]
    rw [hb, hb, eq_div_iff hc]
    show (Real.pi - (w.im - η) / (1 - 2 * η / Real.pi)) * (1 - 2 * η / Real.pi) = _
    rw [sub_mul, div_mul_cancel₀ _ hc, mul_comm, e]
    ring
  · have hb : ∀ t, bdist .right t = t := fun t => by simp [bdist, Side.select]
    rw [hb, hb]
    rfl

theorem bank_of_bdist {σ : Side} {t : ℝ} (h : bdist σ t = 0) : t = bankCoord σ := by
  cases σ
  · have hb : bdist .left t = Real.pi - t := by simp [bdist, Side.select]
    have hc : bankCoord .left = Real.pi := by simp [bankCoord, Side.select]
    rw [hc]; linarith
  · have hb : bdist .right t = t := by simp [bdist, Side.select]
    have hc : bankCoord .right = 0 := by simp [bankCoord, Side.select]
    rw [hc]; linarith

/-- **The far end, pulled back to the closed strip.** -/
theorem far_joined {G : ℂ → ℂ} {g : ℂ → ℝ} (hG : DifferentiableOn ℂ G Sopen) (hGi : InjOn G Sopen)
    (hg : ContDiffOn ℝ 1 g Sopen) (h01 : ∀ w, 0 ≤ g w ∧ g w ≤ 1) (hz : Vanish g)
    (hE : ∫⁻ w in Sopen, dens g w ≤ ENNReal.ofReal (1 / 100)) {D : Set ℂ} (hD : IsPreconnected D)
    (hDB : ∀ B ⊆ Sopen, IsCompact B → ¬ D ⊆ G '' B)
    (hfr : ∀ u ∈ Sopen, 1 / 2 < g u → g u < 1 → G u ∉ D) {η : ℝ} (hη : 0 < η) (hη4 : η ≤ 1 / 4)
    {w : ℂ} (hw : w ∈ Sopen) (h1 : g (shrink η w) = 1) (hwD : G (shrink η w) ∈ D) {N : ℝ}
    (hN : |w.re| + 1 ≤ N) :
    ∃ σ : Side, ∃ C : Set ℂ, IsPreconnected C ∧ w ∈ C ∧ (∃ y ∈ C, y.im = bankCoord σ) ∧
      ∀ u ∈ C, u ∈ Sclosed ∧ |u.re| ≤ N ∧ bdist σ u.im ≤ 1 ∧ g (shrink η u) = 1 := by
  have hpi := Real.pi_gt_three
  have hη' : η ≤ Real.pi / 4 := by linarith
  obtain ⟨hc, hc'⟩ := factor_mem hη hη'
  have hcp : 0 < 1 - 2 * η / Real.pi := by linarith
  have e : (1 - 2 * η / Real.pi) * Real.pi = Real.pi - 2 * η := by field_simp
  have hlo : η < (shrink η w).im := by
    show η < η + (1 - 2 * η / Real.pi) * w.im
    linarith [mul_pos hcp hw.1]
  have hhi : (shrink η w).im < Real.pi - η := by
    show η + (1 - 2 * η / Real.pi) * w.im < Real.pi - η
    linarith [mul_lt_mul_of_pos_left hw.2 hcp]
  obtain ⟨C, hC, hwC, hCp, σ, hσ, y, hy, hyη⟩ :=
    far_reaches hG hGi hg h01 hz hE hD hDB hfr h1 hwD hη hη4 hlo hhi
  refine ⟨σ, grow η '' C, hC.image _ (continuous_grow η).continuousOn,
    ⟨_, hwC, grow_shrink hη hη' w⟩, ⟨_, ⟨y, hy, rfl⟩, ?_⟩, ?_⟩
  · apply bank_of_bdist
    rw [bdist_grow hη hη', hyη, sub_self, zero_div]
  · rintro _ ⟨u, hu, rfl⟩
    obtain ⟨hu1, hu2, hu3⟩ := hCp u hu
    refine ⟨⟨div_nonneg (by linarith [hu2.1]) hcp.le, ?_⟩, ?_, ?_, ?_⟩
    · show (u.im - η) / (1 - 2 * η / Real.pi) ≤ Real.pi
      rw [div_le_iff₀ hcp, mul_comm, e]
      linarith [hu2.2]
    · show |u.re| ≤ N
      have h2 : |u.re - w.re| < 1 := hu3
      have h3 := abs_add_le (u.re - w.re) w.re
      rw [sub_add_cancel] at h3
      linarith
    · rw [bdist_grow hη hη', div_le_iff₀ hcp]
      linarith [hσ u hu]
    · rw [shrink_grow hη hη']; exact hu1

end CriticalFK.P301
