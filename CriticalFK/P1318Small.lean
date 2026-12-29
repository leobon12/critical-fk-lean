import CriticalFK.P1318Tests

/-! P1318: a test in `U`, cut off near the complement of an open set `C` of full area in `U`: the rest
has small mean, small variance and small mass. No probability. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory TopologicalSpace IGBlueprint IGBlueprint.Lib.N22_1Fin
namespace CriticalFK.P1318
open LQGMetric

/-- The variance is controlled by the square integral. -/
theorem green_le {A : Window} (hA : Anch A) (R : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ χ : PlaneTest,
    (∀ z ∉ Metric.closedBall (0 : ℂ) R, χ z = 0) →
      greenCov (points A) χ χ ≤ C * ∫ z, χ z ^ 2 := by
  rcases (A : Set ℂ).eq_empty_or_nonempty with he | hne
  · refine ⟨0, le_rfl, fun χ _ => ?_⟩
    have he' : points A = ∅ := he
    rw [he', Lib.N29_8Plane.greenCov_empty, zero_mul]
  obtain ⟨C, hC, hCb⟩ := hA.local_bound R
  refine ⟨C, hC, fun d hd0 => ?_⟩
  have hBc : IsCompact (Metric.closedBall (0 : ℂ) R) := isCompact_closedBall 0 R
  have hI : 0 ≤ ∫ z, d z ^ 2 := integral_nonneg fun _ => sq_nonneg _
  refine gc_le hA hne (mul_nonneg hC hI) fun f => ?_
  have hfc : Continuous f.1 := f.2.1.continuous
  have h1 : ∫ z, f.1 z * d z = ∫ z in Metric.closedBall (0 : ℂ) R, f.1 z * d z := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_).symm
    rw [hd0 z hz, mul_zero]
  have h3 : ∫ z in Metric.closedBall (0 : ℂ) R, d z ^ 2 = ∫ z, d z ^ 2 := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
    rw [hd0 z hz]; ring
  have h2 := LQGMetric.MarkovVer2.sq_integral_mul_le
    (μ := volume.restrict (Metric.closedBall (0 : ℂ) R))
    ((hfc.pow 2).continuousOn.integrableOn_compact hBc)
    ((d.continuous.pow 2).continuousOn.integrableOn_compact hBc)
    ((hfc.mul d.continuous).continuousOn.integrableOn_compact hBc)
  rw [h1]
  calc _ ≤ _ := h2
    _ ≤ (C * En A f.1) * ∫ z, d z ^ 2 := by
      rw [h3]
      exact mul_le_mul_of_nonneg_right (hCb f.1 f.2) hI
    _ = _ := by ring

theorem rest_apply (φ ρ : PlaneTest) (z : ℂ) : (φ - mulT φ ρ) z = φ z * (1 - ρ z) := by
  show φ z - φ z * ρ z = _
  ring

theorem rest_abs {φ ρ : PlaneTest} (h : ∀ z, 0 ≤ ρ z ∧ ρ z ≤ 1) (z : ℂ) :
    |(φ - mulT φ ρ) z| ≤ |φ z| := by
  rw [rest_apply, abs_mul]
  refine mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 ⟨?_, ?_⟩) <;> linarith [(h z).1, (h z).2]

theorem rest_supp (φ ρ : PlaneTest) : tsupport (φ - mulT φ ρ) ⊆ tsupport φ :=
  closure_mono fun z hz h => hz (by
    show (φ - mulT φ ρ) z = 0
    rw [rest_apply, h, zero_mul])

theorem rest_ae {r : ℕ → PlaneTest} {U C : Set ℂ} (hv : volume (U \ C) = 0)
    (hr : ∀ z ∈ C, ∀ᶠ n in atTop, r n z = 1) {φ : PlaneTest} (hφ : tsupport φ ⊆ U) :
    ∀ᵐ z ∂(volume : Measure ℂ), Tendsto (fun n => (φ - mulT φ (r n)) z) atTop (𝓝 0) := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hv] with z hz
  simp only [rest_apply]
  by_cases hzU : z ∈ U
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hr z (by by_contra h; exact hz ⟨hzU, h⟩)] with n hn
    rw [hn, sub_self, mul_zero]
  · have h0 : φ z = 0 := image_eq_zero_of_notMem_tsupport fun h => hzU (hφ h)
    simp only [h0, zero_mul]
    exact tendsto_const_nhds

theorem rest_one {φ : PlaneTest} {δ : ℕ → PlaneTest} (h1 : ∀ n z, |δ n z| ≤ |φ z|)
    (h : ∀ᵐ z ∂(volume : Measure ℂ), Tendsto (fun n => δ n z) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z, |δ n z|) atTop (𝓝 0) := by
  have := tendsto_integral_of_dominated_convergence (μ := (volume : Measure ℂ))
    (F := fun n z => |δ n z|) (f := fun _ => (0 : ℝ)) (fun z => |φ z|)
    (fun n => (δ n).continuous.abs.aestronglyMeasurable)
    (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).abs
    (fun n => ae_of_all _ fun z => by rw [Real.norm_eq_abs, abs_abs]; exact h1 n z)
    (h.mono fun z hz => by simpa using hz.abs)
  simpa using this

theorem rest_two {φ : PlaneTest} {δ : ℕ → PlaneTest} (h1 : ∀ n z, |δ n z| ≤ |φ z|)
    (h : ∀ᵐ z ∂(volume : Measure ℂ), Tendsto (fun n => δ n z) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z, δ n z ^ 2) atTop (𝓝 0) := by
  have i2 : Integrable fun z => φ z ^ 2 := by
    have h2 := (mulT φ φ).continuous.integrable_of_hasCompactSupport (μ := (volume : Measure ℂ))
      (mulT φ φ).hasCompactSupport
    exact h2.congr (ae_of_all _ fun z => (sq (φ z)).symm)
  have := tendsto_integral_of_dominated_convergence (μ := (volume : Measure ℂ))
    (F := fun n z => δ n z ^ 2) (f := fun _ => (0 : ℝ)) (fun z => φ z ^ 2)
    (fun n => ((δ n).continuous.pow 2).aestronglyMeasurable) i2
    (fun n => ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact sq_le_sq.2 (h1 n z))
    (h.mono fun z hz => by simpa using hz.pow 2)
  simpa using this

theorem mean_abs {m : PlaneField} {val : ℂ → ℝ} {B : ℝ} (hB : ∀ z, |val z| ≤ B) {δ : PlaneTest}
    (hm : m δ = ∫ z, val z * δ z) : |m δ| ≤ B * ∫ z, |δ z| := by
  rw [hm, ← Real.norm_eq_abs, ← integral_const_mul]
  refine norm_integral_le_of_norm_le
    ((δ.continuous.integrable_of_hasCompactSupport δ.hasCompactSupport).abs.const_mul B)
    (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (hB z) (abs_nonneg _)

/-- **The rest is small.** -/
theorem rest_small {ρ : Idx → PlaneTest} (h01 : ∀ c z, 0 ≤ ρ c z ∧ ρ c z ≤ 1)
    (hρ : ∀ (O : Window) (K : Set ℂ), IsCompact K → K ⊆ points O →
      ∃ c, tsupport (ρ c) ⊆ points O ∧ ∀ z ∈ K, ρ c z = 1)
    {U C : Window} (hC : Anch C) (hv : volume (points U \ points C) = 0) {m : PlaneField}
    {val : ℂ → ℝ} {B : ℝ} (hB : ∀ z, |val z| ≤ B)
    (hm : ∀ φ : PlaneTest, tsupport φ ⊆ points U → m φ = ∫ z, val z * φ z)
    (φ : PlaneTest) (hφ : tsupport φ ⊆ points U) {ε : ℝ} (hε : 0 < ε) :
    ∃ c, tsupport (ρ c) ⊆ points C ∧ |mass (φ - mulT φ (ρ c))| ≤ ε ∧
      |m (φ - mulT φ (ρ c))| ≤ ε ∧
      greenCov (points C) (φ - mulT φ (ρ c) : PlaneTest) (φ - mulT φ (ρ c) : PlaneTest) ≤ ε := by
  choose c hc1 hc2 using fun n =>
    hρ C (exhaustK C n) (exhaustK C n).isCompact (exhaustK_subset C n)
  have hr : ∀ z ∈ points C, ∀ᶠ n in atTop, ρ (c n) z = 1 := fun z hz => by
    obtain ⟨N, hN⟩ := exists_exhaustK_superset C (isCompact_singleton (x := z))
      (singleton_subset_iff.2 hz)
    filter_upwards [eventually_ge_atTop N] with n hn
    exact hc2 n z (exhaustK_mono C hn (hN rfl))
  have hae := rest_ae hv hr hφ
  have h1 := fun n => rest_abs (φ := φ) (h01 (c n))
  have t1 := rest_one h1 hae
  have t2 := rest_two h1 hae
  obtain ⟨R, hR⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : ℂ)
  obtain ⟨M, -, hM⟩ := green_le hC R
  have t1' := t1.const_mul B
  have t2' := t2.const_mul M
  rw [mul_zero] at t1' t2'
  obtain ⟨n, e0, e1, e2⟩ := ((t1.eventually (gt_mem_nhds hε)).and
    ((t1'.eventually (gt_mem_nhds hε)).and (t2'.eventually (gt_mem_nhds hε)))).exists
  refine ⟨c n, hc1 n, ?_, ?_, ?_⟩
  · exact abs_integral_le_integral_abs.trans e0.le
  · exact (mean_abs hB (hm _ ((rest_supp _ _).trans hφ))).trans e1.le
  · refine (hM _ fun z hz => ?_).trans e2.le
    rw [rest_apply, image_eq_zero_of_notMem_tsupport fun h => hz (hR h), zero_mul]

end CriticalFK.P1318
