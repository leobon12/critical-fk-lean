import CriticalFK.F03ArcPrimitive
import CriticalFK.F03PVUnique

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology

namespace CriticalFK.F03

lemma hilbert_kernel_intervalIntegrable {A B t u v : ℝ} {f : ℝ → ℝ}
    (hAB : A ≤ B) (huv : u ≤ v) (hu : A ≤ u) (hv : v ≤ B)
    (hf : IntervalIntegrable f volume A B) (hne : ∀ x ∈ Icc u v, x ≠ t) :
    IntervalIntegrable (fun x => f x / (x - t)) volume u v := by
  have hi : IntervalIntegrable f volume u v := hf.mono_set (by
    rw [uIcc_of_le huv, uIcc_of_le hAB]
    exact Icc_subset_Icc hu hv)
  have hk : ContinuousOn (fun x : ℝ => (x - t)⁻¹) (uIcc u v) := by
    rw [uIcc_of_le huv]
    exact (continuousOn_id.sub continuousOn_const).inv₀ (fun x hx => sub_ne_zero.mpr (hne x hx))
  simpa only [div_eq_mul_inv] using hi.mul_continuousOn hk

lemma integral_arcWeight_kernel {A B t u v : ℝ}
    (ht : t ∈ Ioo A B) (huv : u ≤ v) (hu : A ≤ u) (hv : v ≤ B)
    (hne : ∀ x ∈ Icc u v, x ≠ t) :
    (∫ x in u..v, arcWeight A B x / (x - t)) =
      arcLogPrimitive A B t v - arcLogPrimitive A B t u := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv
    (arcLogPrimitive_continuousOn ht hu hv hne)
  · intro x hx
    exact arcLogPrimitive_hasDerivAt ht ⟨hu.trans_lt hx.1, hx.2.trans_le hv⟩
      (hne x ⟨hx.1.le, hx.2.le⟩)
  · exact hilbert_kernel_intervalIntegrable (ht.1.le.trans ht.2.le) huv hu hv
      (arcWeight_intervalIntegrable (ht.1.trans ht.2)) hne

lemma truncatedHilbert_arcWeight {A B t ε : ℝ}
    (ht : t ∈ Ioo A B) (hε : 0 < ε)
    (hεA : ε ≤ t - A) (hεB : ε ≤ B - t) :
    truncatedHilbert A B (arcWeight A B) t ε =
      2 * (log (arcLogDen A B t (t + ε)) - log (arcLogDen A B t (t - ε))) /
        cutRoot A B t := by
  unfold truncatedHilbert
  rw [integral_arcWeight_kernel ht (by linarith) le_rfl (by linarith [ht.2])
    (fun x hx => by linarith [hx.2]),
    integral_arcWeight_kernel ht (by linarith) (by linarith [ht.1]) le_rfl
      (fun x hx => by linarith [hx.1])]
  obtain ⟨hL, hR⟩ := arcLogPrimitive_endpoints ht
  rw [hL, hR]
  unfold arcLogPrimitive
  rw [show t - ε - t = -ε by ring, show t + ε - t = ε by ring, log_neg_eq_log]
  ring

/-- The sole singular identity needed for finite-interval Hilbert inversion. -/
theorem arcWeight_hilbert_zero {A B t : ℝ} (ht : t ∈ Ioo A B) :
    Tendsto (truncatedHilbert A B (arcWeight A B) t) (𝓝[>] 0) (𝓝 0) := by
  have hp := arcLogDen_pos ht ⟨ht.1.le, ht.2.le⟩
  have hlog : ContinuousAt (fun x => log (arcLogDen A B t x)) t :=
    (arcLogDen_continuous A B t).continuousAt.log hp.ne'
  have hplus : Tendsto (fun ε : ℝ => t + ε) (𝓝[>] 0) (𝓝 t) := by
    simpa using (tendsto_const_nhds.add (tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0)))
  have hminus : Tendsto (fun ε : ℝ => t - ε) (𝓝[>] 0) (𝓝 t) := by
    simpa using (tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0)))
  have hlim := ((hlog.tendsto.comp hplus).sub (hlog.tendsto.comp hminus)).const_mul 2
  have hlim' := hlim.div_const (cutRoot A B t)
  have he : truncatedHilbert A B (arcWeight A B) t =ᶠ[𝓝[>] 0]
      (fun ε => 2 * (log (arcLogDen A B t (t + ε)) -
        log (arcLogDen A B t (t - ε))) / cutRoot A B t) := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (sub_pos.mpr ht.1)).filter_mono nhdsWithin_le_nhds,
      (eventually_lt_nhds (sub_pos.mpr ht.2)).filter_mono nhdsWithin_le_nhds] with ε hε hεA hεB
    exact truncatedHilbert_arcWeight ht hε hεA.le hεB.le
  apply Filter.Tendsto.congr' he.symm
  simpa only [sub_self, mul_zero, zero_div, Function.comp_def] using hlim'

lemma truncatedHilbert_const_mul (A B t ε k : ℝ) (f : ℝ → ℝ) :
    truncatedHilbert A B (fun x => k * f x) t ε = k * truncatedHilbert A B f t ε := by
  unfold truncatedHilbert
  simp_rw [mul_div_assoc, intervalIntegral.integral_const_mul]
  ring

/-- The full nullspace in the integrable, interior-continuous class. -/
theorem hilbert_nullspace {A B : ℝ} {f : ℝ → ℝ}
    (hAB : A < B) (hc : ContinuousOn f (Ioo A B))
    (hi : IntervalIntegrable f volume A B)
    (hPV : ∀ t ∈ Ioo A B,
      Tendsto (truncatedHilbert A B f t) (𝓝[>] 0) (𝓝 0)) :
    ∀ t ∈ Ioo A B, f t = ((∫ x in A..B, f x) / π) * arcWeight A B t := by
  let k := (∫ x in A..B, f x) / π
  apply hilbert_unique_of_integral_eq hAB hc
    ((arcWeight_continuousOn hAB).const_mul k) hi
    ((arcWeight_intervalIntegrable hAB).const_mul k)
  · rw [intervalIntegral.integral_const_mul, integral_arcWeight hAB]
    dsimp [k]
    field_simp
  · exact hPV
  · intro t ht
    have he : truncatedHilbert A B (fun x => k * arcWeight A B x) t =
        (fun ε => k * truncatedHilbert A B (arcWeight A B) t ε) := by
      funext ε
      exact truncatedHilbert_const_mul A B t ε k _
    rw [he]
    simpa using (arcWeight_hilbert_zero ht).const_mul k

end CriticalFK.F03
