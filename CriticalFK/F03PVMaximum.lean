import CriticalFK.F03PVIntegration
import Mathlib.Analysis.Calculus.Deriv.Slope

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology

namespace CriticalFK.F03

lemma tendsto_hilbert_max_boundary {F : ℝ → ℝ} {A B t : ℝ}
    (hF : HasDerivAt F 0 t) :
    Tendsto (fun ε : ℝ =>
      -(F (t - ε) - F t) / ε - (F (t + ε) - F t) / ε -
        F t / (t - A) - F t / (B - t)) (𝓝[>] 0)
      (𝓝 (-F t / (t - A) - F t / (B - t))) := by
  have hm : HasDerivAt (fun ε : ℝ => F (t - ε)) 0 0 := by
    have hg : HasDerivAt (fun ε : ℝ => t - ε) (-1) 0 := by
      simpa only [id_eq] using (hasDerivAt_id (0 : ℝ)).const_sub t
    have hh : HasDerivAt F 0 ((fun ε : ℝ => t - ε) 0) := by
      simpa only [sub_zero] using hF
    convert! hh.comp 0 hg using 1 <;> simp
  have hl : Tendsto (fun ε : ℝ => (F (t - ε) - F t) / ε) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_add, sub_zero, smul_eq_mul, div_eq_mul_inv, mul_comm]
      using hm.tendsto_slope_zero_right
  have hr : Tendsto (fun ε : ℝ => (F (t + ε) - F t) / ε) (𝓝[>] 0) (𝓝 0) := by
    simpa only [smul_eq_mul, div_eq_mul_inv, mul_comm] using hF.tendsto_slope_zero_right
  convert! (((hl.neg.sub hr).sub_const (F t / (t - A))).sub_const (F t / (B - t))) using 1
  · ext ε
    simp only [neg_div]
  · simp [neg_div]

/-- Maximum principle for a primitive with zero Hilbert transform of its
derivative and zero values at the two ends. -/
theorem hilbert_primitive_nonpos {A B : ℝ} {F f : ℝ → ℝ}
    (hAB : A < B) (hF : ContinuousOn F (Icc A B))
    (hder : ∀ x ∈ Ioo A B, HasDerivAt F (f x) x)
    (hf : IntervalIntegrable f volume A B)
    (hleft : F A = 0) (hright : F B = 0)
    (hPV : ∀ t ∈ Ioo A B,
      Tendsto (truncatedHilbert A B f t) (𝓝[>] 0) (𝓝 0)) :
    ∀ x ∈ Icc A B, F x ≤ 0 := by
  intro x hx
  by_contra hnot
  have hxpos : 0 < F x := lt_of_not_ge hnot
  obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc A B).Nonempty from ⟨A, le_rfl, hAB.le⟩) hF
  have hpos : 0 < F t := hxpos.trans_le (hmax hx)
  have htA : A < t := by
    rcases ht.1.eq_or_lt with h | h
    · rw [← h, hleft] at hpos
      exact False.elim (lt_irrefl _ hpos)
    · exact h
  have htB : t < B := by
    rcases ht.2.eq_or_lt with h | h
    · rw [h, hright] at hpos
      exact False.elim (lt_irrefl _ hpos)
    · exact h
  have hzero : f t = 0 :=
    (hmax.isLocalMax (Icc_mem_nhds htA htB)).hasDerivAt_eq_zero (hder t ⟨htA, htB⟩)
  have hder0 : HasDerivAt F 0 t := by simpa only [hzero] using hder t ⟨htA, htB⟩
  have hbound : ∀ᶠ ε : ℝ in 𝓝[>] 0, truncatedHilbert A B f t ε ≤
      -(F (t - ε) - F t) / ε - (F (t + ε) - F t) / ε -
        F t / (t - A) - F t / (B - t) := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (sub_pos.mpr htA)).filter_mono nhdsWithin_le_nhds,
      (eventually_lt_nhds (sub_pos.mpr htB)).filter_mono nhdsWithin_le_nhds] with ε hε hεA hεB
    exact hilbert_truncation_le_at_max ⟨htA, htB⟩ hε hεA.le hεB.le
      hF hder hf hleft hright (fun y hy => hmax hy)
  have h := le_of_tendsto_of_tendsto (hPV t ⟨htA, htB⟩)
    (tendsto_hilbert_max_boundary hder0) hbound
  have ha := div_pos hpos (sub_pos.mpr htA)
  have hb := div_pos hpos (sub_pos.mpr htB)
  rw [neg_div] at h
  linarith

lemma truncatedHilbert_neg (A B : ℝ) (f : ℝ → ℝ) (t ε : ℝ) :
    truncatedHilbert A B (fun x => -f x) t ε = -truncatedHilbert A B f t ε := by
  unfold truncatedHilbert
  simp only [neg_div, intervalIntegral.integral_neg]
  ring

theorem hilbert_primitive_zero {A B : ℝ} {F f : ℝ → ℝ}
    (hAB : A < B) (hF : ContinuousOn F (Icc A B))
    (hder : ∀ x ∈ Ioo A B, HasDerivAt F (f x) x)
    (hf : IntervalIntegrable f volume A B)
    (hleft : F A = 0) (hright : F B = 0)
    (hPV : ∀ t ∈ Ioo A B,
      Tendsto (truncatedHilbert A B f t) (𝓝[>] 0) (𝓝 0)) :
    ∀ x ∈ Icc A B, F x = 0 := by
  have hn : ∀ x ∈ Icc A B, -F x ≤ 0 := by
    apply hilbert_primitive_nonpos (F := fun x => -F x) (f := fun x => -f x) hAB
    · exact hF.neg
    · intro x hx
      exact (hder x hx).neg
    · exact hf.neg
    · simp only [hleft, neg_zero]
    · simp only [hright, neg_zero]
    · intro t ht
      have he : truncatedHilbert A B (fun x => -f x) t =
          (fun ε => -truncatedHilbert A B f t ε) := by
        funext ε
        exact truncatedHilbert_neg A B f t ε
      rw [he]
      simpa only [neg_zero] using (hPV t ht).neg
  intro x hx
  exact le_antisymm (hilbert_primitive_nonpos hAB hF hder hf hleft hright hPV x hx)
    (neg_nonpos.mp (hn x hx))

end CriticalFK.F03
