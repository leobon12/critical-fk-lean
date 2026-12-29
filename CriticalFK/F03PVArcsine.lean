import CriticalFK.F03PVRegularization

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology

namespace CriticalFK.F03

lemma cutParam_mem {A B : ℝ} (hAB : A ≤ B) (θ : ℝ) :
    cutParam A B θ ∈ Icc A B := by
  have hsum := cos_sq_add_sin_sq θ
  unfold cutParam
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hAB) (sq_nonneg (sin θ)),
      show A * (cos θ ^ 2 + sin θ ^ 2) = A by rw [hsum, mul_one]]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hAB) (sq_nonneg (cos θ)),
      show B * (cos θ ^ 2 + sin θ ^ 2) = B by rw [hsum, mul_one]]

lemma integral_arcWeight_mul {A B : ℝ} (hAB : A < B) (k : ℝ → ℝ) :
    (∫ x in A..B, arcWeight A B x * k x) =
      π * angleAverage (fun θ => k (cutParam A B θ)) := by
  have he : (fun x => arcWeight A B x * k x) = (fun x => k x / cutRoot A B x) := by
    funext x; unfold arcWeight; ring
  rw [he, integral_div_cutRoot hAB]
  unfold angleAverage
  field_simp

lemma truncatedHilbert_congr_of_small {A B t ε : ℝ} {f g : ℝ → ℝ}
    (ht : t ∈ Ioo A B) (hε : 0 < ε) (hεA : ε ≤ t - A) (hεB : ε ≤ B - t)
    (hfg : EqOn f g (Icc A B)) :
    truncatedHilbert A B f t ε = truncatedHilbert A B g t ε := by
  have hAc : A ≤ t - ε := by linarith
  have hcB : t + ε ≤ B := by linarith
  unfold truncatedHilbert
  congr 1
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le hAc]
    intro x hx
    change f x / (x - t) = g x / (x - t)
    rw [hfg ⟨hx.1, by linarith [hx.2, ht.2]⟩]
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le hcB]
    intro x hx
    change f x / (x - t) = g x / (x - t)
    rw [hfg ⟨by linarith [hx.1, ht.1], hx.2⟩]

lemma hilbert_congr {A B t L : ℝ} {f g : ℝ → ℝ} (ht : t ∈ Ioo A B)
    (hfg : EqOn f g (Icc A B))
    (hg : Tendsto (truncatedHilbert A B g t) (𝓝[>] 0) (𝓝 L)) :
    Tendsto (truncatedHilbert A B f t) (𝓝[>] 0) (𝓝 L) := by
  apply hg.congr'
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (sub_pos.mpr ht.1)).filter_mono nhdsWithin_le_nhds,
    (eventually_lt_nhds (sub_pos.mpr ht.2)).filter_mono nhdsWithin_le_nhds] with ε hε hεA hεB
  exact (truncatedHilbert_congr_of_small ht hε hεA.le hεB.le hfg).symm

/-- A finite Hilbert transform as a nonsingular arcsine average of divided differences. -/
theorem hilbert_arcsine_divided {A B t : ℝ} {f h k : ℝ → ℝ}
    (ht : t ∈ Ioo A B) (hkc : ContinuousOn k (Icc A B))
    (hf : ∀ x ∈ Icc A B, f x = arcWeight A B x * h x)
    (hk : ∀ x ∈ Icc A B, x ≠ t → (h x - h t) / (x - t) = k x) :
    Tendsto (truncatedHilbert A B f t) (𝓝[>] 0)
      (𝓝 (π * angleAverage (fun θ => k (cutParam A B θ)))) := by
  have hAB := ht.1.trans ht.2
  have hi : IntervalIntegrable (fun x => arcWeight A B x * k x) volume A B :=
    (arcWeight_intervalIntegrable hAB).mul_continuousOn (by
      simpa only [uIcc_of_le hAB.le] using hkc)
  have hae : (fun x => arcWeight A B x * k x) =ᵐ[volume.restrict (uIoc A B)]
      (fun x => arcWeight A B x * ((h x - h t) / (x - t))) := by
    filter_upwards [Measure.ae_ne _ t, ae_restrict_mem measurableSet_uIoc] with x hxt hx
    rw [uIoc_of_le hAB.le] at hx
    rw [hk x ⟨hx.1.le, hx.2⟩ hxt]
  have hlim := hilbert_arcWeight_mul ht (hi.congr_ae hae)
  rw [← intervalIntegral.integral_congr_ae_restrict hae, integral_arcWeight_mul hAB] at hlim
  exact hilbert_congr ht hf hlim

end CriticalFK.F03
