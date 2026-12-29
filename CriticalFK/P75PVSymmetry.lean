import CriticalFK.P75PVKernel
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology
namespace CriticalFK.P75

lemma truncated_bilinear_integrable {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g)
    {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun p : ℝ × ℝ => cutReciprocal ε (p.2-p.1)*(g p.1*f p.2))
      (volume.prod volume) := by
  apply (hg.mul_prod hf).bdd_mul
  · exact ((cutReciprocal_measurable ε).comp (by fun_prop)).aestronglyMeasurable
  · exact ae_of_all _ fun p => cutReciprocal_norm_le hε (p.2-p.1)

lemma fullTruncatedHilbert_skew {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g)
    {ε : ℝ} (hε : 0 < ε) :
    (∫ t : ℝ, g t*fullTruncatedHilbert f t ε) =
      -(∫ t : ℝ, f t*fullTruncatedHilbert g t ε) := by
  have h := truncated_bilinear_integrable hf hg hε
  have he (t : ℝ) : g t*fullTruncatedHilbert f t ε =
      ∫ x : ℝ, cutReciprocal ε (x-t)*(g t*f x) := by
    rw [fullTruncatedHilbert, ← integral_const_mul]
    congr 1
    funext x
    ring
  simp_rw [he]
  rw [integral_integral_swap h]
  have hp (x : ℝ) : (∫ t : ℝ, cutReciprocal ε (x-t)*(g t*f x)) =
      -(f x*fullTruncatedHilbert g x ε) := by
    rw [fullTruncatedHilbert, ← integral_const_mul, ← integral_neg]
    apply integral_congr_ae
    exact ae_of_all _ fun t => by
      dsimp only
      rw [show x-t = -(t-x) by ring, cutReciprocal_odd]
      ring
  simp_rw [hp]
  rw [integral_neg]

lemma fullTruncatedHilbert_symmetrized {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g)
    {ε : ℝ} (hε : 0 < ε) :
    2*(∫ t : ℝ, g t*fullTruncatedHilbert f t ε) =
      ∫ p : ℝ × ℝ, cutReciprocal ε (p.2-p.1)*(g p.1*f p.2-f p.1*g p.2)
        ∂(volume.prod volume) := by
  have hfg := truncated_bilinear_integrable hf hg hε
  have hgf := truncated_bilinear_integrable hg hf hε
  have he (p : ℝ × ℝ) : cutReciprocal ε (p.2-p.1)*(g p.1*f p.2-f p.1*g p.2) =
      cutReciprocal ε (p.2-p.1)*(g p.1*f p.2)-
        cutReciprocal ε (p.2-p.1)*(f p.1*g p.2) := by ring
  simp_rw [he]
  rw [integral_sub hfg hgf, integral_prod _ hfg, integral_prod _ hgf]
  have hi (a b : ℝ → ℝ) (t : ℝ) :
      (∫ x : ℝ, cutReciprocal ε (x-t)*(a t*b x)) = a t*fullTruncatedHilbert b t ε := by
    rw [fullTruncatedHilbert, ← integral_const_mul]
    congr 1
    funext x
    ring
  simp_rw [hi]
  rw [fullTruncatedHilbert_skew hg hf hε]
  ring

end CriticalFK.P75
