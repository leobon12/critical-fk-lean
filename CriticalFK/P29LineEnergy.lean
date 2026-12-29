import CriticalFK.P29ComplexFTC
import CriticalFK.P29CauchySchwarz

noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal

namespace CriticalFK.P29

/-- The one-dimensional energy controls every increment of an AC curve. -/
theorem dist_sq_le_interval_energy {f g : ℝ → ℂ} {a b c d : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hg : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ uIoc a b → HasDerivAt f (g t) t)
    (hgm : AEStronglyMeasurable g (volume.restrict (uIoc a b)))
    (h2 : IntegrableOn (fun t => ‖g t‖ ^ 2) (uIoc a b))
    (hc : c ∈ uIcc a b) (hd : d ∈ uIcc a b) :
    dist (f d) (f c) ^ 2 ≤ (max a b - min a b) * ∫ t in uIoc a b, ‖g t‖ ^ 2 := by
  haveI : IsFiniteMeasure (volume.restrict (uIoc a b)) :=
    ⟨by simp [Measure.restrict_apply_univ, uIoc]⟩
  have hLp := (memLp_two_iff_integrable_sq_norm hgm).mpr h2
  have hgi : IntervalIntegrable g volume a b :=
    intervalIntegrable_iff.mpr (hLp.integrable (by norm_num))
  have hdist := dist_le_integral_speed hf hg hgi hc hd
  have hCS := integral_nonneg_sq_le hgm.norm
    (Eventually.of_forall fun _ => norm_nonneg _) h2
  have hvol : (volume.restrict (uIoc a b) univ).toReal = max a b - min a b := by
    rw [Measure.restrict_apply_univ, uIoc, Real.volume_Ioc, ENNReal.toReal_ofReal]
    exact sub_nonneg.mpr (min_le_max)
  rw [hvol] at hCS
  exact (pow_le_pow_left₀ dist_nonneg hdist 2).trans hCS

end CriticalFK.P29
