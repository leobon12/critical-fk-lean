import CriticalFK.F03ArcPV

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology

namespace CriticalFK.F03

lemma tendsto_split_integral {A B t : ℝ} {f : ℝ → ℝ}
    (ht : t ∈ Ioo A B) (hi : IntervalIntegrable f volume A B) :
    Tendsto (fun ε : ℝ => (∫ x in A..t - ε, f x) + ∫ x in t + ε..B, f x)
      (𝓝 0) (𝓝 (∫ x in A..B, f x)) := by
  have hAB := ht.1.le.trans ht.2.le
  have hcL : ContinuousOn (fun u => ∫ x in A..u, f x) (Icc A B) := by
    simpa only [uIcc_of_le hAB] using
      intervalIntegral.continuousOn_primitive_interval' hi (left_mem_uIcc : A ∈ uIcc A B)
  have hcR : ContinuousOn (fun u => ∫ x in u..B, f x) (Icc A B) := by
    have he : (fun u => ∫ x in u..B, f x) = -(fun u => ∫ x in B..u, f x) := by
      funext u
      exact intervalIntegral.integral_symm (f := f) (μ := volume) B u
    rw [he]
    simpa only [uIcc_of_le hAB] using
      (intervalIntegral.continuousOn_primitive_interval' hi (right_mem_uIcc : B ∈ uIcc A B)).neg
  have hL := (hcL.continuousAt (Icc_mem_nhds ht.1 ht.2)).tendsto.comp
    (show Tendsto (fun ε : ℝ => t - ε) (𝓝 0) (𝓝 t) by
      simpa using tendsto_const_nhds.sub (tendsto_id : Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0)))
  have hR := (hcR.continuousAt (Icc_mem_nhds ht.1 ht.2)).tendsto.comp
    (show Tendsto (fun ε : ℝ => t + ε) (𝓝 0) (𝓝 t) by
      simpa using tendsto_const_nhds.add (tendsto_id : Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0)))
  have hiL : IntervalIntegrable f volume A t := hi.mono_set (by
    rw [uIcc_of_le hAB, uIcc_of_le ht.1.le]
    exact Icc_subset_Icc le_rfl ht.2.le)
  have hiR : IntervalIntegrable f volume t B := hi.mono_set (by
    rw [uIcc_of_le hAB, uIcc_of_le ht.2.le]
    exact Icc_subset_Icc ht.1.le le_rfl)
  simpa only [Function.comp_def, intervalIntegral.integral_add_adjacent_intervals hiL hiR]
    using hL.add hR

/-- Subtracting the value at the pole reduces the weighted transform to an ordinary integral. -/
theorem hilbert_arcWeight_mul {A B t : ℝ} {h : ℝ → ℝ}
    (ht : t ∈ Ioo A B)
    (hi : IntervalIntegrable (fun x => arcWeight A B x * ((h x - h t) / (x - t))) volume A B) :
    Tendsto (truncatedHilbert A B (fun x => arcWeight A B x * h x) t) (𝓝[>] 0)
      (𝓝 (∫ x in A..B, arcWeight A B x * ((h x - h t) / (x - t)))) := by
  let k := fun x => arcWeight A B x * ((h x - h t) / (x - t))
  have he : truncatedHilbert A B (fun x => arcWeight A B x * h x) t =ᶠ[𝓝[>] 0]
      (fun ε => h t * truncatedHilbert A B (arcWeight A B) t ε +
        ((∫ x in A..t - ε, k x) + ∫ x in t + ε..B, k x)) := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (sub_pos.mpr ht.1)).filter_mono nhdsWithin_le_nhds,
      (eventually_lt_nhds (sub_pos.mpr ht.2)).filter_mono nhdsWithin_le_nhds] with ε hε hεA hεB
    change 0 < ε at hε
    have hAc : A ≤ t - ε := by linarith
    have hcB : t + ε ≤ B := by linarith
    have hAB := ht.1.le.trans ht.2.le
    have hIL := hilbert_kernel_intervalIntegrable (t := t) hAB hAc le_rfl (by linarith [ht.2])
      (arcWeight_intervalIntegrable (ht.1.trans ht.2)) (fun x hx => by linarith [hx.2])
    have hIR := hilbert_kernel_intervalIntegrable (t := t) hAB hcB (by linarith [ht.1]) le_rfl
      (arcWeight_intervalIntegrable (ht.1.trans ht.2)) (fun x hx => by linarith [hx.1])
    have hkL : IntervalIntegrable k volume A (t - ε) := hi.mono_set (by
      rw [uIcc_of_le hAB, uIcc_of_le hAc]
      exact Icc_subset_Icc le_rfl (by linarith [ht.2]))
    have hkR : IntervalIntegrable k volume (t + ε) B := hi.mono_set (by
      rw [uIcc_of_le hAB, uIcc_of_le hcB]
      exact Icc_subset_Icc (by linarith [ht.1]) le_rfl)
    have hfun : (fun x => arcWeight A B x * h x / (x - t)) =
        (fun x => h t * (arcWeight A B x / (x - t)) + k x) := by
      funext x
      dsimp [k]
      ring
    unfold truncatedHilbert
    rw [hfun, intervalIntegral.integral_add (hIL.const_mul _) hkL,
      intervalIntegral.integral_add (hIR.const_mul _) hkR,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    ring
  apply Filter.Tendsto.congr' he.symm
  have hlim := ((arcWeight_hilbert_zero ht).const_mul (h t)).add
    ((tendsto_split_integral ht hi).mono_left nhdsWithin_le_nhds)
  simpa only [mul_zero, zero_add] using hlim

end CriticalFK.F03
