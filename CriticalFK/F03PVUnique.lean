import CriticalFK.F03PVMaximum

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology

namespace CriticalFK.F03

/-- Injectivity of the finite Hilbert transform after fixing the total integral.
No endpoint differentiability or boundedness is required. -/
theorem hilbert_zero_of_integral_zero {A B : ℝ} {f : ℝ → ℝ}
    (hAB : A < B) (hc : ContinuousOn f (Ioo A B))
    (hi : IntervalIntegrable f volume A B) (hm : (∫ x in A..B, f x) = 0)
    (hPV : ∀ t ∈ Ioo A B,
      Tendsto (truncatedHilbert A B f t) (𝓝[>] 0) (𝓝 0)) :
    ∀ x ∈ Ioo A B, f x = 0 := by
  let F : ℝ → ℝ := fun t => ∫ x in A..t, f x
  have hF : ContinuousOn F (Icc A B) := by
    simpa only [uIcc_of_le hAB.le] using
      intervalIntegral.continuousOn_primitive_interval' hi (left_mem_uIcc : A ∈ uIcc A B)
  have hD : ∀ t ∈ Ioo A B, HasDerivAt F (f t) t := by
    intro t ht
    apply intervalIntegral.integral_hasDerivAt_right
    · apply hi.mono_set
      rw [uIcc_of_le ht.1.le, uIcc_of_le hAB.le]
      exact Icc_subset_Icc le_rfl ht.2.le
    · exact ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hc t ht
    · exact hc.continuousAt (Ioo_mem_nhds ht.1 ht.2)
  have hz : ∀ t ∈ Icc A B, F t = 0 :=
    hilbert_primitive_zero hAB hF hD hi (by simp [F]) hm hPV
  intro t ht
  have he : F =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
    exact hz x ⟨hx.1.le, hx.2.le⟩
  exact (hD t ht).unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq he)

lemma truncatedHilbert_sub_of_small {A B t ε : ℝ} {f g : ℝ → ℝ}
    (ht : t ∈ Ioo A B) (hε : 0 < ε)
    (hεA : ε ≤ t - A) (hεB : ε ≤ B - t)
    (hf : IntervalIntegrable f volume A B) (hg : IntervalIntegrable g volume A B) :
    truncatedHilbert A B (fun x => f x - g x) t ε =
      truncatedHilbert A B f t ε - truncatedHilbert A B g t ε := by
  have hpart (u v : ℝ) (huv : u ≤ v) (hu : A ≤ u) (hv : v ≤ B)
      (hne : ∀ x ∈ Icc u v, x ≠ t) (k : ℝ → ℝ) (hk : IntervalIntegrable k volume A B) :
      IntervalIntegrable (fun x => k x / (x - t)) volume u v := by
    have hk' : IntervalIntegrable k volume u v := hk.mono_set (by
      rw [uIcc_of_le huv, uIcc_of_le (ht.1.le.trans ht.2.le)]
      exact Icc_subset_Icc hu hv)
    have hker : ContinuousOn (fun x : ℝ => (x - t)⁻¹) (uIcc u v) := by
      rw [uIcc_of_le huv]
      apply ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const)
      intro x hx
      exact sub_ne_zero.mpr (hne x hx)
    simpa only [div_eq_mul_inv] using hk'.mul_continuousOn hker
  have hAc : A ≤ t - ε := by linarith
  have hcB : t + ε ≤ B := by linarith
  have hFL := hpart A (t - ε) hAc le_rfl (by linarith [ht.2])
    (fun x hx => by linarith [hx.2]) f hf
  have hGL := hpart A (t - ε) hAc le_rfl (by linarith [ht.2])
    (fun x hx => by linarith [hx.2]) g hg
  have hFR := hpart (t + ε) B hcB (by linarith [ht.1]) le_rfl
    (fun x hx => by linarith [hx.1]) f hf
  have hGR := hpart (t + ε) B hcB (by linarith [ht.1]) le_rfl
    (fun x hx => by linarith [hx.1]) g hg
  unfold truncatedHilbert
  simp_rw [sub_div]
  rw [intervalIntegral.integral_sub hFL hGL, intervalIntegral.integral_sub hFR hGR]
  ring

theorem hilbert_unique_of_integral_eq {A B : ℝ} {f g H : ℝ → ℝ}
    (hAB : A < B) (hcF : ContinuousOn f (Ioo A B)) (hcG : ContinuousOn g (Ioo A B))
    (hiF : IntervalIntegrable f volume A B) (hiG : IntervalIntegrable g volume A B)
    (hm : (∫ x in A..B, f x) = ∫ x in A..B, g x)
    (hF : ∀ t ∈ Ioo A B, Tendsto (truncatedHilbert A B f t) (𝓝[>] 0) (𝓝 (H t)))
    (hG : ∀ t ∈ Ioo A B, Tendsto (truncatedHilbert A B g t) (𝓝[>] 0) (𝓝 (H t))) :
    ∀ t ∈ Ioo A B, f t = g t := by
  have hz : ∀ t ∈ Ioo A B, f t - g t = 0 := by
    apply hilbert_zero_of_integral_zero hAB (hcF.sub hcG) (hiF.sub hiG)
    · change (∫ x in A..B, f x - g x) = 0
      rw [intervalIntegral.integral_sub hiF hiG, hm, sub_self]
    · intro t ht
      have he : truncatedHilbert A B (fun x => f x - g x) t =ᶠ[𝓝[>] 0]
          (fun ε => truncatedHilbert A B f t ε - truncatedHilbert A B g t ε) := by
        filter_upwards [self_mem_nhdsWithin,
          (eventually_lt_nhds (sub_pos.mpr ht.1)).filter_mono nhdsWithin_le_nhds,
          (eventually_lt_nhds (sub_pos.mpr ht.2)).filter_mono nhdsWithin_le_nhds] with ε hε hεA hεB
        exact truncatedHilbert_sub_of_small ht hε hεA.le hεB.le hiF hiG
      apply Filter.Tendsto.congr' he.symm
      simpa only [sub_self] using (hF t ht).sub (hG t ht)
  intro t ht
  exact sub_eq_zero.mp (hz t ht)

end CriticalFK.F03
