import CriticalFK.P29ComplexIBP

noncomputable section
open Set MeasureTheory Filter Topology

namespace CriticalFK.P29

/-- The fundamental theorem for an absolutely continuous complex curve. -/
theorem integral_deriv_eq_sub_complex {f g : ℝ → ℂ} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hg : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ uIoc a b → HasDerivAt f (g t) t)
    (hgi : IntervalIntegrable g volume a b) :
    (∫ t in a..b, g t) = f b - f a := by
  have hc (L : ℂ →L[ℝ] ℝ) : L (∫ t in a..b, g t) = L (f b - f a) := by
    rw [← L.intervalIntegral_comp_comm hgi, map_sub]
    have hder : (fun t => L (g t)) =ᵐ[volume.restrict (uIoc a b)]
        deriv (fun t => L (f t)) := by
      change ∀ᵐ t ∂volume.restrict (uIoc a b), L (g t) = deriv (fun t => L (f t)) t
      rw [ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [hg] with t ht htI
      exact (L.hasFDerivAt.comp_hasDerivAt t (ht htI)).deriv.symm
    rw [intervalIntegral.integral_congr_ae_restrict hder]
    exact (L.lipschitzWith.comp_absolutelyContinuousOnInterval hf).integral_deriv_eq_sub
  exact Complex.ext (hc Complex.reCLM) (hc Complex.imCLM)

/-- A curve increment is controlled by the integral of its speed on any larger interval. -/
theorem dist_le_integral_speed {f g : ℝ → ℂ} {a b c d : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hg : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ uIoc a b → HasDerivAt f (g t) t)
    (hgi : IntervalIntegrable g volume a b)
    (hc : c ∈ uIcc a b) (hd : d ∈ uIcc a b) :
    dist (f d) (f c) ≤ ∫ t in uIoc a b, ‖g t‖ := by
  have hsub : uIcc c d ⊆ uIcc a b := uIcc_subset_uIcc hc hd
  have hsub' : uIoc c d ⊆ uIoc a b := by
    intro t ht
    simp only [uIoc, mem_Ioc, uIcc, mem_Icc] at hc hd ht ⊢
    grind
  have hgd : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ uIoc c d → HasDerivAt f (g t) t :=
    hg.mono fun t ht htI => ht (hsub' htI)
  rw [dist_eq_norm, ← integral_deriv_eq_sub_complex (hf.mono hsub) hgd
    (hgi.mono_set hsub)]
  exact intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
    (setIntegral_mono_set hgi.norm.def' (Eventually.of_forall fun t => norm_nonneg (g t))
      (Eventually.of_forall hsub'))

end CriticalFK.P29
