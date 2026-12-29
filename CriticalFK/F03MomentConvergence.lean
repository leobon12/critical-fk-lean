import CriticalFK.F03MomentKernel

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology

namespace CriticalFK.F03

lemma norm_angleAverage_le {f : ℝ → ℝ} {K : ℝ}
    (h : ∀ θ ∈ Icc 0 (π / 2), ‖f θ‖ ≤ K) : ‖angleAverage f‖ ≤ K := by
  have hp : (0 : ℝ) ≤ π / 2 := by positivity
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := π / 2) (f := f) (fun θ hθ => h θ (by
      rw [uIoc_of_le hp] at hθ
      exact ⟨hθ.1.le, hθ.2⟩))
  rw [sub_zero, abs_of_nonneg hp] at hb
  unfold angleAverage
  rw [norm_mul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / π)]
  calc
    _ ≤ (2 / π) * (K * (π / 2)) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = K := by field_simp

lemma tendsto_angleAverage_bounded {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hc : ∀ n, Continuous (F n))
    (hb : ∃ K : ℝ, ∀ᶠ n in atTop, ∀ θ ∈ Icc 0 (π / 2), ‖F n θ‖ ≤ K)
    (hl : ∀ θ ∈ Ioo 0 (π / 2), Tendsto (fun n => F n θ) atTop (𝓝 (f θ))) :
    Tendsto (fun n => angleAverage (F n)) atTop (𝓝 (angleAverage f)) := by
  obtain ⟨K, hK⟩ := hb
  have hp : (0 : ℝ) ≤ π / 2 := by positivity
  have hlim := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (μ := volume) (a := 0) (b := π / 2) (F := F) (f := f) (fun _ => K)
    (Eventually.of_forall (fun n => (hc n).aestronglyMeasurable))
    (hK.mono (fun n hn => Eventually.of_forall (fun θ hθ => hn θ (by
      rw [uIoc_of_le hp] at hθ
      exact ⟨hθ.1.le, hθ.2⟩))))
    (continuous_const.intervalIntegrable _ _)
    (by
      filter_upwards [Measure.ae_ne volume (π / 2)] with θ hθ hmem
      rw [uIoc_of_le hp] at hmem
      exact hl θ ⟨hmem.1, lt_of_le_of_ne hmem.2 hθ⟩)
  exact hlim.const_mul (2 / π)

lemma diskAngleKernel_continuous {A B c : ℝ} (hA : 0 < A) (hAB : A < B) (p : ℕ) :
    Continuous (Function.uncurry (diskAngleKernel A B c p)) := by
  unfold diskAngleKernel Function.uncurry
  apply Continuous.mul
  · unfold arcSqrt; fun_prop
  · apply Continuous.div
    · unfold arcSqrt; fun_prop
    · unfold arcSqrt; fun_prop
    · intro x
      exact mul_ne_zero (arcSqrt_pos hA hAB.le x.1).ne'
        (add_pos (arcSqrt_pos hA hAB.le x.1) (arcSqrt_pos hA hAB.le x.2)).ne'

lemma tendsto_arcSqrt {A B : ℕ → ℝ} {a b : ℝ}
    (ha : Tendsto A atTop (𝓝 a)) (hb : Tendsto B atTop (𝓝 b)) (θ : ℝ) :
    Tendsto (fun n => arcSqrt (A n) (B n) θ) atTop (𝓝 (arcSqrt a b θ)) := by
  exact ((ha.mul_const (cos θ ^ 2)).add (hb.mul_const (sin θ ^ 2))).sqrt

lemma tendsto_diskAngleKernel {A B c : ℕ → ℝ} {a b d : ℝ}
    (ha : Tendsto A atTop (𝓝 a)) (hb : Tendsto B atTop (𝓝 b))
    (hc : Tendsto c atTop (𝓝 d)) (ha0 : 0 ≤ a) (hab : a < b)
    (p : ℕ) {θ : ℝ} (hθ : θ ∈ Ioo 0 (π / 2)) (φ : ℝ) :
    Tendsto (fun n => diskAngleKernel (A n) (B n) (c n) p θ φ) atTop
      (𝓝 (diskAngleKernel a b d p θ φ)) := by
  have hu := tendsto_arcSqrt ha hb θ
  have hv := tendsto_arcSqrt ha hb φ
  have hup := arcSqrt_pos_of_angle ha0 hab hθ
  have hvn : 0 ≤ arcSqrt a b φ := sqrt_nonneg _
  have hden : arcSqrt a b θ * (arcSqrt a b θ + arcSqrt a b φ) ≠ 0 :=
    mul_ne_zero hup.ne' (add_pos_of_pos_of_nonneg hup hvn).ne'
  exact ((hc.sub hu).pow p).mul
    (((hu.pow 2).sub ha).mul (hb.sub (hu.pow 2)) |>.div (hu.mul (hu.add hv)) hden)

/-- Dominated convergence for the double-angle moment kernel. -/
theorem diskMoment_tendsto {A B c : ℕ → ℝ} {a b d : ℝ}
    (hA : ∀ n, 0 < A n) (hAB : ∀ n, A n < B n)
    (ha : Tendsto A atTop (𝓝 a)) (hb : Tendsto B atTop (𝓝 b))
    (hc : Tendsto c atTop (𝓝 d)) (ha0 : 0 ≤ a) (hab : a < b) (p : ℕ) :
    Tendsto (fun n => diskMoment (A n) (B n) (c n) p) atTop (𝓝 (diskMoment a b d p)) := by
  have hscale : Tendsto (fun n => (|c n| + sqrt (B n)) ^ p * B n) atTop
      (𝓝 ((|d| + sqrt b) ^ p * b)) := ((hc.abs.add hb.sqrt).pow p).mul hb
  let K := (|d| + sqrt b) ^ p * b + 1
  have hK : ∀ᶠ n in atTop, (|c n| + sqrt (B n)) ^ p * B n ≤ K :=
    (hscale.eventually (eventually_lt_nhds (lt_add_one _))).mono (fun _ h => h.le)
  have hkbound : ∀ᶠ n in atTop, ∀ θ φ : ℝ,
      ‖diskAngleKernel (A n) (B n) (c n) p θ φ‖ ≤ K := by
    filter_upwards [hK] with n hn θ φ
    exact (diskAngleKernel_norm_le (hA n).le (hAB n) p θ φ).trans hn
  have hcont (n : ℕ) := diskAngleKernel_continuous (c := c n) (hA n) (hAB n) p
  have hinner (θ : ℝ) (hθ : θ ∈ Ioo 0 (π / 2)) :
      Tendsto (fun n => angleAverage (diskAngleKernel (A n) (B n) (c n) p θ)) atTop
        (𝓝 (angleAverage (diskAngleKernel a b d p θ))) := by
    apply tendsto_angleAverage_bounded
    · intro n
      simpa only [Function.comp_def, Function.uncurry, id_eq] using
        (hcont n).comp (continuous_const.prodMk continuous_id : Continuous (fun φ : ℝ => (θ, φ)))
    · exact ⟨K, hkbound.mono (fun n hn φ _ => hn θ φ)⟩
    · intro φ _
      exact tendsto_diskAngleKernel ha hb hc ha0 hab p hθ φ
  have houter : Tendsto
      (fun n => angleAverage (fun θ => angleAverage (diskAngleKernel (A n) (B n) (c n) p θ))) atTop
      (𝓝 (angleAverage (fun θ => angleAverage (diskAngleKernel a b d p θ)))) := by
    apply tendsto_angleAverage_bounded
    · intro n
      unfold angleAverage
      exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (hcont n) 0 (π / 2)).const_mul _
    · refine ⟨K, hkbound.mono ?_⟩
      intro n hn θ _
      exact norm_angleAverage_le (fun φ _ => hn θ φ)
    · exact hinner
  have he : (fun n => diskMoment (A n) (B n) (c n) p) =
      (fun n => angleAverage (fun θ => angleAverage (diskAngleKernel (A n) (B n) (c n) p θ)) / 4) := by
    funext n
    exact diskMoment_angle (hA n).le (hAB n) p
  rw [he, diskMoment_angle ha0 hab p]
  exact houter.div_const 4

end CriticalFK.F03
