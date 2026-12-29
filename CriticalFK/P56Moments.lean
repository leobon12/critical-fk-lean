import CriticalFK.P56Covariance
import LQGMetric.Dimension.GMCMomentPos2Exp

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P56
open S31

theorem continuousOn_diskRegular {z : ℂ} {r : ℝ} {K : Set ℂ} {t₀ : ℝ}
    (hA : Admissible z r K t₀) : ContinuousOn (fun x => diskRegular z r x x) K := by
  have hc := (MoT.S03A1A.split_zb z r).gc.comp
    (continuous_id.prodMk continuous_id).continuousOn
    (show MapsTo (fun x : ℂ => (x,x)) K
      (points (MoT.S03F2.ballWin z r) ×ˢ points (MoT.S03F2.ballWin z r)) from
      fun x hx => ⟨hA.2.2.1 hx,hA.2.2.1 hx⟩)
  exact hc.congr fun x hx => diskRegular_eq hA.1 (hA.2.2.1 hx) (hA.2.2.1 hx)

theorem circle_exp_moment {z : ℂ} {r : ℝ} {K : Set ℂ} {t₀ T : ℝ}
    (hA : Admissible z r K t₀) (hT : t₀ ≤ T) {x : ℂ} (hx : x ∈ K) (c : ℝ) :
    Integrable (fun h => Real.exp (c * circle h x T)) (S01.diskLaw z r) ∧
      (∫ h, Real.exp (c * circle h x T) ∂S01.diskLaw z r) =
      Real.exp (c^2 * (T + diskRegular z r x x) / 2) := by
  have h := A1_ExactCovariance_of z r K t₀ hA
  have hm := LQGMetric.DGMC.integral_exp_mul_of_hasGaussianLaw
    (h.1.hasGaussianLaw_eval (⟨x,hx⟩,⟨T,hT⟩)) (h.2.1 x hx T hT).1 c
  have hv := h.2.2.1 x hx T hT T hT
  rw [covariance_self (measurable_circle_eval x T).aemeasurable, min_self] at hv
  simpa only [hv] using hm

theorem integrable_circle_exp {z : ℂ} {r : ℝ} {K : Set ℂ} {t₀ T : ℝ}
    (hA : Admissible z r K t₀) (hT : t₀ ≤ T) (c : ℝ) :
    Integrable (fun p : Fld (S01.diskWindow z r) × ℂ => Real.exp (c * circle p.1 p.2 T))
      ((S01.diskLaw z r).prod (volume.restrict K)) := by
  letI := (A1_ExactCovariance_of z r K t₀ hA).1.isProbabilityMeasure
  have hm : Measurable (fun p : Fld (S01.diskWindow z r) × ℂ => circle p.1 p.2 T) := by
    have hf : Measurable (fun p : Fld (S01.diskWindow z r) × ℂ => (p.1,p.2,T)) :=
      measurable_fst.prodMk (measurable_snd.prodMk measurable_const)
    simpa only [Function.comp_def] using (measurable_circle _).comp hf
  apply (integrable_prod_iff' (measurable_const.mul hm |>.exp.aestronglyMeasurable)).2
  constructor
  · filter_upwards [ae_restrict_mem hA.2.1.measurableSet] with x hx
    exact (circle_exp_moment hA hT hx c).1
  · have hc : ContinuousOn (fun x => Real.exp (c^2 * (T+diskRegular z r x x)/2)) K :=
      Real.continuous_exp.comp_continuousOn
        ((continuousOn_const.mul (continuousOn_const.add (continuousOn_diskRegular hA))).div_const 2)
    apply (hc.integrableOn_compact hA.2.1).congr
    filter_upwards [ae_restrict_mem hA.2.1.measurableSet] with x hx
    simp only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact (circle_exp_moment hA hT hx c).2.symm

theorem abs_mul_exp_le (c v : ℝ) :
    |v * Real.exp (c*v)| ≤ Real.exp ((c+1)*v) + Real.exp ((c-1)*v) := by
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  by_cases hv : 0 ≤ v
  · rw [abs_of_nonneg hv]
    have he : v ≤ Real.exp v := by linarith [Real.add_one_le_exp v]
    calc
      v * Real.exp (c*v) ≤ Real.exp v * Real.exp (c*v) := mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
      _ = Real.exp ((c+1)*v) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [abs_of_neg (lt_of_not_ge hv)]
    have he : -v ≤ Real.exp (-v) := by linarith [Real.add_one_le_exp (-v)]
    calc
      -v * Real.exp (c*v) ≤ Real.exp (-v) * Real.exp (c*v) := mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
      _ = Real.exp ((c-1)*v) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := le_add_of_nonneg_left (Real.exp_pos _).le

theorem integrable_circle_mul_exp {z : ℂ} {r : ℝ} {K : Set ℂ} {t₀ T : ℝ}
    (hA : Admissible z r K t₀) (hT : t₀ ≤ T) (c : ℝ) :
    Integrable (fun p : Fld (S01.diskWindow z r) × ℂ => circle p.1 p.2 T * Real.exp (c * circle p.1 p.2 T))
      ((S01.diskLaw z r).prod (volume.restrict K)) := by
  have hm : Measurable (fun p : Fld (S01.diskWindow z r) × ℂ => circle p.1 p.2 T) := by
    have hf : Measurable (fun p : Fld (S01.diskWindow z r) × ℂ => (p.1,p.2,T)) :=
      measurable_fst.prodMk (measurable_snd.prodMk measurable_const)
    simpa only [Function.comp_def] using (measurable_circle _).comp hf
  exact ((integrable_circle_exp hA hT (c+1)).add (integrable_circle_exp hA hT (c-1))).mono'
    (hm.mul (measurable_const.mul hm).exp).aestronglyMeasurable
    (ae_of_all _ fun p => abs_mul_exp_le c (circle p.1 p.2 T))

theorem integrable_affine_exp {z : ℂ} {r : ℝ} {K : Set ℂ} {t₀ T : ℝ}
    (hA : Admissible z r K t₀) (hT : t₀ ≤ T) (a c d e : ℝ) :
    Integrable (fun p : Fld (S01.diskWindow z r) × ℂ =>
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

theorem integrable_exponential {z : ℂ} {r : ℝ} {K : Set ℂ} {t₀ T : ℝ}
    (hA : Admissible z r K t₀) (hT : t₀ ≤ T) (γ : ℝ) :
    Integrable (fun p : Fld (S01.diskWindow z r) × ℂ => exponential γ T p.1 p.2)
      ((S01.diskLaw z r).prod (volume.restrict K)) := by
  simpa only [exponential, sub_eq_add_neg, one_mul, zero_mul, add_zero] using
    integrable_affine_exp hA hT 1 0 γ (-(γ^2*T/2))

theorem integrable_weighted_exponential {z : ℂ} {r : ℝ} {K : Set ℂ} {t₀ T : ℝ}
    (hA : Admissible z r K t₀) (hT : t₀ ≤ T) (γ δ b : ℝ) :
    Integrable (fun p : Fld (S01.diskWindow z r) × ℂ =>
      exponential γ T p.1 p.2 * weight δ (deficit b p.1 p.2 T))
      ((S01.diskLaw z r).prod (volume.restrict K)) := by
  by_cases hδ : δ = 0
  · subst δ
    have hi := integrable_affine_exp hA hT (2*(b+2*T)) (-2) γ (-(γ^2*T/2))
    apply hi.congr
    exact ae_of_all _ fun p => by
      change (2*(b+2*T)+ -2*circle p.1 p.2 T)*Real.exp (γ*circle p.1 p.2 T+ -(γ^2*T/2)) =
        exponential γ T p.1 p.2 * S31.weight 0 (deficit b p.1 p.2 T)
      simp only [exponential,S31.weight,↓reduceIte,deficit,sub_eq_add_neg]
      ring
  · have hi := ((integrable_exponential hA hT γ).sub
      (integrable_affine_exp hA hT 1 0 (γ+2*δ) (-(γ^2*T/2)-2*δ*(b+2*T)))).div_const δ
    apply hi.congr
    exact ae_of_all _ fun p => by
      change (exponential γ T p.1 p.2 - (1+0*circle p.1 p.2 T)*
        Real.exp ((γ+2*δ)*circle p.1 p.2 T+ (-(γ^2*T/2)-2*δ*(b+2*T)))) / δ =
        exponential γ T p.1 p.2 * S31.weight δ (deficit b p.1 p.2 T)
      simp only [exponential,S31.weight,if_neg hδ,deficit,zero_mul,add_zero,one_mul]
      have he : Real.exp ((γ+2*δ)*circle p.1 p.2 T+ (-(γ^2*T/2)-2*δ*(b+2*T))) =
          Real.exp (γ*circle p.1 p.2 T-γ^2*T/2) *
            Real.exp (-2*δ*(b+2*T-circle p.1 p.2 T)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [he]
      ring

end CriticalFK.P56
