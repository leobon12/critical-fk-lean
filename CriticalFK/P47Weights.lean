import CriticalFK.P47Vague

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P47
open S01 MoT.S03A2

theorem localMeasure_withDensity {U : Window} {μ : Measure ℂ}
    (hμ : LocalMeasure U μ) {w : ℂ → ℝ} (hw : ContinuousOn w (points U)) :
    LocalMeasure U (μ.withDensity (fun z => ENNReal.ofReal (w z))) := by
  refine ⟨withDensity_absolutelyContinuous _ _ hμ.1, ?_⟩
  intro K hK hKU
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hw.mono hKU)
  rw [withDensity_apply _ hK.measurableSet]
  refine (setLIntegral_mono measurable_const fun z hz =>
    ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hC z hz))).trans_lt ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hμ.2 K hK hKU)

theorem goodChaos_withDensity {U : Window} {μ : Measure ℂ}
    (hμ : GoodChaos U μ) {w : ℂ → ℝ} (hw : ContinuousOn w (points U))
    (hpos : ∀ z ∈ points U, 0 < w z) :
    GoodChaos U (μ.withDensity (fun z => ENNReal.ofReal (w z))) := by
  have hr : μ.restrict (points U) = μ :=
    Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; exact hμ.1.1)
  have hm : AEMeasurable w μ := by rw [← hr]; exact hw.aemeasurable U.isOpen.measurableSet
  refine ⟨localMeasure_withDensity hμ.1 hw,
    fun z => withDensity_absolutelyContinuous _ _ (hμ.2.1 z), ?_⟩
  intro V hV hVU hne
  apply pos_iff_ne_zero.mpr
  intro hzero
  have hh := (withDensity_apply_eq_zero' hm.ennreal_ofReal).mp hzero
  have he : {z | ENNReal.ofReal (w z) ≠ 0} ∩ V = V := by
    apply inter_eq_right.mpr
    intro z hz
    exact (ENNReal.ofReal_pos.mpr (hpos z (hVU hz))).ne'
  rw [he] at hh
  exact (hμ.2.2 V hV hVU hne).ne' hh

/-- Continuous nonnegative weights varying locally uniformly preserve vague convergence. -/
theorem vague_withDensity {U : Window} {m : ℕ → Measure ℂ} {μ : Measure ℂ}
    (h : Vg (points U) m μ) (hm : LocFin (points U) m)
    {w : ℂ → ℝ} {wn : ℕ → ℂ → ℝ}
    (hw : ContinuousOn w (points U)) (hw0 : ∀ z, 0 ≤ w z)
    (hwn : ∀ n, AEMeasurable (wn n) (m n)) (hwn0 : ∀ n z, 0 ≤ wn n z)
    (ht : ∀ K, IsCompact K → K ⊆ points U →
      TendstoUniformlyOn wn w atTop K) :
    Vg (points U) (fun n => (m n).withDensity (fun z => ENNReal.ofReal (wn n z)))
      (μ.withDensity (fun z => ENNReal.ofReal (w z))) := by
  have hl := localMeasure_withDensity (U := U) ⟨h.1, h.2.1⟩ hw
  refine ⟨hl.1, hl.2, ?_⟩
  intro f hf hfc hfU
  have hFc := continuous_mul_supp hf U.isOpen hfU hw
  have hFs : tsupport (fun z => w z * f z) ⊆ tsupport f := tsupport_mul_subset_right
  have hFcc : HasCompactSupport (fun z => w z * f z) := hfc.mul_left
  have hF := h.2.2 _ hFc hFcc (hFs.trans hfU)
  have habs : tsupport (fun z => |f z|) ⊆ tsupport f := by
    apply closure_mono
    intro z hz
    simpa only [Function.mem_support, ne_eq, abs_eq_zero] using hz
  have hacc : HasCompactSupport (fun z => |f z|) :=
    hfc.of_isClosed_subset (isClosed_tsupport _) habs
  have hA := h.2.2 _ hf.abs hacc (habs.trans hfU)
  have hr : μ.restrict (points U) = μ :=
    Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; exact h.1)
  have hwm : AEMeasurable w μ := by rw [← hr]; exact hw.aemeasurable U.isOpen.measurableSet
  have he : ∫ z, f z ∂μ.withDensity (fun z => ENNReal.ofReal (w z)) =
      ∫ z, w z * f z ∂μ := by
    rw [integral_withDensity_eq_integral_toReal_smul₀ hwm.ennreal_ofReal
      (ae_of_all _ fun z => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hw0 _), smul_eq_mul]
  rw [he]
  have hd : Tendsto (fun n => ∫ z, f z ∂(m n).withDensity
      (fun z => ENNReal.ofReal (wn n z)) - ∫ z, w z * f z ∂m n) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    let A := ∫ z, |f z| ∂μ
    have hA0 : 0 ≤ A := integral_nonneg fun z => abs_nonneg _
    let δ := ε / (2 * (A + 1))
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hnear := (Metric.tendstoUniformlyOn_iff.mp (ht _ hfc hfU)) δ hδ
    filter_upwards [hnear, hm _ hfc hfU,
      hA.eventually (gt_mem_nhds (lt_add_one A))] with n hn hfin hbound
    have hi : Integrable f (m n) := integrable_cc hf hfc subset_rfl hfin
    have hiw : Integrable (fun z => w z * f z) (m n) :=
      integrable_cc hFc hFcc hFs hfin
    have hle : ∀ z, ‖wn n z * f z - w z * f z‖ ≤ δ * |f z| := by
      intro z
      by_cases hz : z ∈ tsupport f
      · rw [← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (by simpa only [Real.dist_eq, abs_sub_comm] using (hn z hz).le)
          (abs_nonneg _)
      · simp [image_eq_zero_of_notMem_tsupport hz]
    have hid : Integrable (fun z => wn n z * f z - w z * f z) (m n) :=
      (hi.abs.const_mul δ).mono' ((hwn n).mul hf.measurable.aemeasurable |>.sub hFc.measurable.aemeasurable).aestronglyMeasurable
        (ae_of_all _ hle)
    have hin : Integrable (fun z => wn n z * f z) (m n) := by
      exact (hid.add hiw).congr (ae_of_all _ fun z => sub_add_cancel _ _)
    rw [integral_withDensity_eq_integral_toReal_smul₀ (hwn n).ennreal_ofReal
      (ae_of_all _ fun z => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hwn0 n _), smul_eq_mul]
    rw [← integral_sub hin hiw, dist_zero_right]
    calc ‖∫ z, wn n z * f z - w z * f z ∂m n‖
        ≤ ∫ z, δ * |f z| ∂m n := norm_integral_le_of_norm_le (hi.abs.const_mul δ) (ae_of_all _ hle)
      _ = δ * ∫ z, |f z| ∂m n := integral_const_mul _ _
      _ ≤ δ * (A + 1) := mul_le_mul_of_nonneg_left hbound.le hδ.le
      _ = ε / 2 := by dsimp [δ]; field_simp
      _ < ε := half_lt_self hε
  simpa using hd.add hF

end CriticalFK.P47
