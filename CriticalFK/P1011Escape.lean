import CriticalFK.P971Plan

/-! Just before a region is cut off, its points approach the driver tangentially
to the real axis; the real part of the reciprocal Loewner coordinate diverges. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace CriticalFK.P1011
open QuantumZipper (H fwdHull fwdMap)
open InteractingSLE (IsLoewnerTrace)
open P105 (CutOff)

/-- In a narrow cone around the real axis the real part controls the norm. -/
theorem half_norm_le {z : ℂ} (h0 : 0 ≤ z.arg)
    (h : z.arg ≤ Real.pi / 4 ∨ Real.pi - z.arg ≤ Real.pi / 4) : ‖z‖ / 2 ≤ |z.re| := by
  have hq : (1 : ℝ) / 2 ≤ Real.cos (Real.pi / 4) := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hc : (1 : ℝ) / 2 ≤ |Real.cos z.arg| := by
    rcases h with h | h
    · exact (hq.trans (Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos]) h)).trans
        (le_abs_self _)
    · have h1 := Real.cos_le_cos_of_nonneg_of_le_pi (sub_nonneg.2 (Complex.arg_le_pi z))
        (by linarith [Real.pi_pos]) h
      rw [Real.cos_pi_sub] at h1
      exact (hq.trans h1).trans (neg_le_abs _)
  rw [← Complex.norm_mul_cos_arg z, abs_mul, abs_of_nonneg (norm_nonneg z)]
  nlinarith [norm_nonneg z]

/-- Real part of the reciprocal of a small number in the narrow cone. -/
theorem le_abs_inv_re {z : ℂ} (hz : z ≠ 0) (h : ‖z‖ / 2 ≤ |z.re|) {M : ℝ} (hM : 0 < M)
    (hs : ‖z‖ ≤ 1 / (2 * M)) : M ≤ |(z⁻¹).re| := by
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
  rw [Complex.inv_re, abs_div, Complex.normSq_eq_norm_sq, abs_of_pos (by positivity : 0 < ‖z‖ ^ 2),
    le_div_iff₀ (by positivity)]
  rw [le_div_iff₀ (by positivity)] at hs
  nlinarith

variable {W : ℝ → ℝ} {η : ℝ → ℂ} {s : ℝ} {U : Set ℂ}

/-- The images of the region shrink to the driver. -/
theorem radial (hη : IsLoewnerTrace W η) (hW : Continuous W) (hW0 : W 0 = 0) (hs : 0 < s)
    (c : CutOff W η s U) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ u in 𝓝[<] s, ∀ z ∈ U, ‖fwdMap W u z‖ ≤ ε := by
  obtain ⟨ρ, hρ, hWρ⟩ := Metric.continuous_iff.1 hW s (ε / 4) (by positivity)
  filter_upwards [Ioo_mem_nhdsLT hs, Ioo_mem_nhdsLT (show s - ρ < s by linarith),
    Ioo_mem_nhdsLT (show s - (ε / 6) ^ 2 < s by nlinarith)] with u hu hu1 hu2 z hz
  have hsu : 0 < s - u := sub_pos.2 hu.2
  have near : ∀ t, u ≤ t → t ≤ s → |W t - W s| < ε / 4 := fun t h1 h2 => by
    have := hWρ t (by rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]; linarith [hu1.1])
    rwa [Real.dist_eq] at this
  have hM : ∀ r ∈ Icc (0 : ℝ) (s - u), |W (u + r) - W u| ≤ ε / 2 := fun r hr => by
    have h1 := abs_lt.1 (near (u + r) (by linarith [hr.1]) (by linarith [hr.2]))
    have h2 := abs_lt.1 (near u le_rfl hu.2.le)
    exact abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
  have h1 : z ∈ fwdHull W (u + (s - u)) \ fwdHull W u := by
    rw [add_sub_cancel]
    exact ⟨c.dead hz, (CutOff.dom hη hW hW0 c hu.1.le hu.2 hz).2⟩
  rw [QuantumZipper.fwdHull_add_diff hW hu.1.le hsu.le] at h1
  have h2 := QuantumZipper.CaraR.fwdHull_subset_closedBall
    (A := fun r => W (u + r) - W u) (by fun_prop) hsu hM h1.2
  rw [mem_closedBall, dist_zero_right] at h2
  have h3 : Real.sqrt (s - u) ≤ ε / 6 :=
    Real.sqrt_le_iff.2 ⟨by positivity, by linarith [hu2.1]⟩
  linarith

/-- The images of a point of the region enter the narrow cone around the real axis. -/
theorem angular (hη : IsLoewnerTrace W η) (hW : Continuous W) (hW0 : W 0 = 0) (hs : 0 < s)
    (c : CutOff W η s U) {q : ℂ} (hq : q ∈ U) :
    ∀ᶠ u in 𝓝[<] s, (fwdMap W u q).arg ≤ Real.pi / 4 ∨
      Real.pi - (fwdMap W u q).arg ≤ Real.pi / 4 := by
  set p := η s with hp
  have hpm : p ∈ η '' Icc 0 s := ⟨s, ⟨hs.le, le_rfl⟩, rfl⟩
  obtain ⟨R₀, hR₀⟩ :=
    ((InteractingSLE.isBounded_fwdHull hW s).subset c.dead).subset_closedBall p
  set R := max R₀ 1 with hR
  have hR1 : ∀ z ∈ U, ‖z - p‖ ≤ R := fun z hz =>
    ((dist_eq_norm z p) ▸ mem_closedBall.1 (hR₀ hz)).trans (le_max_left _ _)
  have hRp : 0 < R := lt_max_of_lt_right one_pos
  set A := max (Real.log R - Real.log ‖q - p‖) 0 with hA
  have hA0 : 0 ≤ A := le_max_right _ _
  set B := 4 * A + 1 with hB
  have hBp : 0 < B := by positivity
  set δ := R * Real.exp (-B) with hδ
  have hδp : 0 < δ := by positivity
  have hδR : δ < R := mul_lt_of_lt_one_right hRp (Real.exp_lt_one_iff.2 (by linarith))
  have hlog : Real.log (R / δ) = B := by
    rw [hδ, div_mul_eq_div_div, div_self hRp.ne',
      Real.log_div one_ne_zero (Real.exp_pos _).ne', Real.log_one, Real.log_exp]
    ring
  have hsmall : Real.pi * ((Real.log R - Real.log ‖q - p‖) / Real.log (R / δ)) ≤ Real.pi / 4 := by
    have h1 : Real.log R - Real.log ‖q - p‖ ≤ A := le_max_left _ _
    have h2 : (Real.log R - Real.log ‖q - p‖) / Real.log (R / δ) ≤ 1 / 4 := by
      rw [hlog, div_le_iff₀ hBp]
      linarith
    nlinarith [Real.pi_pos]
  have hc : ContinuousWithinAt η (Ici 0) s := hη.2.1 s hs.le
  obtain ⟨r, hr, hrη⟩ := Metric.continuousWithinAt_iff.1 hc δ hδp
  filter_upwards [Ioo_mem_nhdsLT hs, Ioo_mem_nhdsLT (show s - r < s by linarith)] with u hu hur
  have hηδ : ∀ t ∈ Icc u s, ‖η t - p‖ < δ := fun t ht => by
    have := hrη (show t ∈ Ici 0 from hu.1.le.trans ht.1) (by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [ht.2])]
      linarith [ht.1, hur.1])
    rwa [dist_eq_norm] at this
  exact (CutOff.one_side hη hW hW0 c hu.1.le hu.2 hpm hδp hδR hηδ hR1).imp
    (fun h => (h q hq).trans hsmall) (fun h => (h q hq).trans hsmall)

/-- **The reciprocal coordinate of a point which is cut off escapes horizontally.** -/
theorem Gap2_of : CriticalFK.P971.Gap2 := by
  intro W η s U hη hW hW0 hs c q hq
  refine tendsto_atTop.2 fun b => ?_
  have hM : 0 < |b| + 1 := by positivity
  filter_upwards [Ioo_mem_nhdsLT hs, angular hη hW hW0 hs c hq,
    radial hη hW hW0 hs c (show 0 < 1 / (2 * (|b| + 1)) by positivity)] with u hu ha hr
  have him : 0 < (fwdMap W u q).im :=
    QuantumZipper.FwdHolo.mapsTo_fwdMap hW hu.1.le (CutOff.dom hη hW hW0 c hu.1.le hu.2 hq)
  have hne : fwdMap W u q ≠ 0 := fun h => by simp [h] at him
  have := le_abs_inv_re hne (half_norm_le (Complex.arg_nonneg_iff.2 him.le) ha) hM (hr q hq)
  linarith [le_abs_self b]

end CriticalFK.P1011
