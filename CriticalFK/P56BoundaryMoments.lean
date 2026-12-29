import CriticalFK.P56BoundaryEvents
import CriticalFK.P56Moments

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P56.Boundary
open S32

theorem line_regular_continuous {z r t₀ : ℝ} {K : Set ℝ}
    (hA : Admissible z r K t₀) :
    ContinuousOn (fun x : ℝ => S31.diskRegular z r (x : ℂ) (x : ℂ)) K := by
  exact (P56.continuousOn_diskRegular (admissible_real_image hA)).comp
    Complex.continuous_ofReal.continuousOn (fun x hx => mem_image_of_mem _ hx)

theorem integrable_circle_exp {z : ℝ} {r : ℝ} {K : Set ℝ} {t₀ T : ℝ}
    (hA : Admissible z r K t₀) (hT : t₀ ≤ T) (c : ℝ) :
    Integrable (fun p : Fld (S01.diskWindow z r) × ℝ => Real.exp (c * circle p.1 p.2 T))
      ((S01.diskLaw z r).prod (volume.restrict K)) := by
  letI := (A1_ExactCovariance_of z r _ t₀ (admissible_real_image hA)).1.isProbabilityMeasure
  have hm := measurable_line (U := S01.diskWindow z r) T
  apply (integrable_prod_iff' (measurable_const.mul hm |>.exp.aestronglyMeasurable)).2
  constructor
  · filter_upwards [ae_restrict_mem hA.2.1.measurableSet] with x hx
    exact (P56.circle_exp_moment (admissible_real_image hA) hT (mem_image_of_mem Complex.ofReal hx) c).1
  · have hc : ContinuousOn (fun x : ℝ => Real.exp (c^2 * (T+S31.diskRegular z r (x : ℂ) (x : ℂ))/2)) K :=
      Real.continuous_exp.comp_continuousOn
        ((continuousOn_const.mul (continuousOn_const.add (line_regular_continuous hA))).div_const 2)
    apply (hc.integrableOn_compact hA.2.1).congr
    filter_upwards [ae_restrict_mem hA.2.1.measurableSet] with x hx
    simp only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact (P56.circle_exp_moment (admissible_real_image hA) hT (mem_image_of_mem Complex.ofReal hx) c).2.symm

theorem integrable_circle_mul_exp {z : ℝ} {r : ℝ} {K : Set ℝ} {t₀ T : ℝ}
    (hA : Admissible z r K t₀) (hT : t₀ ≤ T) (c : ℝ) :
    Integrable (fun p : Fld (S01.diskWindow z r) × ℝ => circle p.1 p.2 T * Real.exp (c * circle p.1 p.2 T))
      ((S01.diskLaw z r).prod (volume.restrict K)) := by
  have hm := measurable_line (U := S01.diskWindow z r) T
  exact ((integrable_circle_exp hA hT (c+1)).add (integrable_circle_exp hA hT (c-1))).mono'
    (hm.mul (measurable_const.mul hm).exp).aestronglyMeasurable
    (ae_of_all _ fun p => abs_mul_exp_le c (circle p.1 p.2 T))

theorem integrable_affine_exp {z : ℝ} {r : ℝ} {K : Set ℝ} {t₀ T : ℝ}
    (hA : Admissible z r K t₀) (hT : t₀ ≤ T) (a c d e : ℝ) :
    Integrable (fun p : Fld (S01.diskWindow z r) × ℝ =>
      (a + c * circle p.1 p.2 T) * Real.exp (d * circle p.1 p.2 T + e))
      ((S01.diskLaw z r).prod (volume.restrict K)) := by
  have hi := (((integrable_circle_exp hA hT d).const_mul a).add
    ((integrable_circle_mul_exp hA hT d).const_mul c)).mul_const (Real.exp e)
  apply hi.congr
  exact ae_of_all _ fun p => by
    change (a * Real.exp (d * circle p.1 p.2 T) + c * (circle p.1 p.2 T *
      Real.exp (d * circle p.1 p.2 T))) * Real.exp e =
      (a+c*circle p.1 p.2 T)*Real.exp (d*circle p.1 p.2 T+e)
    erw [Real.exp_add]
    ring

theorem integrable_exponential {z : ℝ} {r : ℝ} {K : Set ℝ} {t₀ T : ℝ}
    (hA : Admissible z r K t₀) (hT : t₀ ≤ T) (γ : ℝ) :
    Integrable (fun p : Fld (S01.diskWindow z r) × ℝ => exponential γ T p.1 p.2)
      ((S01.diskLaw z r).prod (volume.restrict K)) := by
  simpa only [exponential, Kernel.exponential, sub_eq_add_neg, one_mul, zero_mul, add_zero] using
    integrable_affine_exp hA hT 1 0 γ (-(γ^2*T/2))

theorem integrable_weighted_exponential {z : ℝ} {r : ℝ} {K : Set ℝ} {t₀ T : ℝ}
    (hA : Admissible z r K t₀) (hT : t₀ ≤ T) (γ δ b : ℝ) :
    Integrable (fun p : Fld (S01.diskWindow z r) × ℝ =>
      exponential γ T p.1 p.2 * weight δ (deficit b p.1 p.2 T))
      ((S01.diskLaw z r).prod (volume.restrict K)) := by
  by_cases hδ : δ = 0
  · subst δ
    have hi := integrable_affine_exp hA hT (2*(b+criticalExponent*T)) (-2) γ (-(γ^2*T/2))
    apply hi.congr
    exact ae_of_all _ fun p => by
      change (2*(b+criticalExponent*T)+ -2*circle p.1 p.2 T)*Real.exp (γ*circle p.1 p.2 T+ -(γ^2*T/2)) =
        exponential γ T p.1 p.2 * S31.weight 0 (deficit b p.1 p.2 T)
      simp only [exponential, Kernel.exponential,S31.weight,↓reduceIte,deficit, Kernel.deficit,sub_eq_add_neg]
      ring
  · have hi := ((integrable_exponential hA hT γ).sub
      (integrable_affine_exp hA hT 1 0 (γ+2*δ) (-(γ^2*T/2)-2*δ*(b+criticalExponent*T)))).div_const δ
    apply hi.congr
    exact ae_of_all _ fun p => by
      change (exponential γ T p.1 p.2 - (1+0*circle p.1 p.2 T)*
        Real.exp ((γ+2*δ)*circle p.1 p.2 T+ (-(γ^2*T/2)-2*δ*(b+criticalExponent*T)))) / δ =
        exponential γ T p.1 p.2 * S31.weight δ (deficit b p.1 p.2 T)
      simp only [exponential, Kernel.exponential,S31.weight,if_neg hδ,deficit, Kernel.deficit,zero_mul,add_zero,one_mul]
      have he : Real.exp ((γ+2*δ)*circle p.1 p.2 T+ (-(γ^2*T/2)-2*δ*(b+criticalExponent*T))) =
          Real.exp (γ*circle p.1 p.2 T-γ^2*T/2) *
            Real.exp (-2*δ*(b+criticalExponent*T-circle p.1 p.2 T)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [he]
      ring

end CriticalFK.P56.Boundary
