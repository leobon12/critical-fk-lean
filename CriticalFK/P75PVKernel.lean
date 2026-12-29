import CriticalFK.P75EndpointHilbert
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology
namespace CriticalFK.P75

def cutReciprocal (ε s : ℝ) : ℝ := if ε ≤ |s| then s⁻¹ else 0

lemma cutReciprocal_measurable (ε : ℝ) : Measurable (cutReciprocal ε) := by
  unfold cutReciprocal
  exact Measurable.ite (measurableSet_le measurable_const continuous_abs.measurable)
    measurable_id.inv measurable_const

lemma cutReciprocal_odd (ε s : ℝ) : cutReciprocal ε (-s) = -cutReciprocal ε s := by
  simp only [cutReciprocal, abs_neg, inv_neg]
  split_ifs <;> simp

lemma cutReciprocal_norm_le {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    ‖cutReciprocal ε s‖ ≤ ε⁻¹ := by
  unfold cutReciprocal
  split_ifs with h
  · rw [norm_inv, Real.norm_eq_abs]
    exact inv_anti₀ hε h
  · simp only [norm_zero]
    positivity

def fullTruncatedHilbert (f : ℝ → ℝ) (t ε : ℝ) : ℝ :=
  ∫ x : ℝ, cutReciprocal ε (x-t)*f x

lemma integrable_cutReciprocal_mul {f : ℝ → ℝ} (hf : Integrable f)
    {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    Integrable (fun x => cutReciprocal ε (x-t)*f x) := by
  apply hf.bdd_mul
  · exact ((cutReciprocal_measurable ε).comp (by fun_prop)).aestronglyMeasurable
  · exact ae_of_all _ fun x => cutReciprocal_norm_le hε (x-t)

lemma fullTruncatedHilbert_translate {f : ℝ → ℝ} (t ε : ℝ) :
    fullTruncatedHilbert f t ε = ∫ s : ℝ, cutReciprocal ε s*f (t+s) := by
  rw [fullTruncatedHilbert, ← integral_add_left_eq_self
    (fun x => cutReciprocal ε (x-t)*f x) t]
  congr 1
  funext s
  simp

lemma symmetric_cutReciprocal_integrable {ε : ℝ} (hε : 0 < ε) :
    Integrable ((Icc (-2:ℝ) 2).indicator (cutReciprocal ε)) := by
  apply IntegrableOn.integrable_indicator _ measurableSet_Icc
  apply Integrable.of_bound
  · exact (cutReciprocal_measurable ε).aestronglyMeasurable
  · exact ae_of_all _ fun s => cutReciprocal_norm_le hε s

lemma integral_symmetric_cutReciprocal (ε : ℝ) :
    (∫ s : ℝ, (Icc (-2:ℝ) 2).indicator (cutReciprocal ε) s) = 0 := by
  have ho (s : ℝ) : (Icc (-2:ℝ) 2).indicator (cutReciprocal ε) (-s) =
      -((Icc (-2:ℝ) 2).indicator (cutReciprocal ε) s) := by
    have he : -s ∈ Icc (-2:ℝ) 2 ↔ s ∈ Icc (-2:ℝ) 2 := by
      simp only [mem_Icc]
      constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
    simp only [indicator, he, cutReciprocal_odd]
    split_ifs <;> simp
  have h := integral_neg_eq_self ((Icc (-2:ℝ) 2).indicator (cutReciprocal ε)) volume
  simp_rw [ho] at h
  rw [integral_neg] at h
  linarith

lemma quarter_root_div {s : ℝ} (hs : 0 ≤ s) :
    sqrt (sqrt s)/s = s^(-(3:ℝ)/4) := by
  rcases eq_or_lt_of_le hs with he | he
  · subst s
    norm_num
  rw [sqrt_eq_rpow, sqrt_eq_rpow, ← rpow_mul hs]
  norm_num
  conv_lhs => arg 2; rw [← rpow_one s]
  rw [← rpow_sub he]
  norm_num

def pvMajorant (s : ℝ) : ℝ :=
  (Icc (-2:ℝ) 2).indicator (fun s => sqrt (sqrt |s|)/|s|) s

lemma pvMajorant_nonneg (s : ℝ) : 0 ≤ pvMajorant s := by
  unfold pvMajorant
  apply indicator_nonneg
  intro _ _
  positivity

lemma pvMajorant_integrable : Integrable pvMajorant := by
  unfold pvMajorant
  apply IntegrableOn.integrable_indicator _ measurableSet_Icc
  have hi : IntegrableOn (fun s : ℝ => ‖s‖^(-(3:ℝ)/4)) (Metric.ball (0:ℝ) 3) := by
    apply integrableOn_ball_of_norm_le_rpow (C := 1) (α := 3/4) (by norm_num) (by norm_num)
    · exact ae_of_all _ fun s => by
        rw [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (norm_nonneg _) _)]
        norm_num
    · exact (by fun_prop : Measurable (fun s : ℝ => sqrt (sqrt |s|)/|s|)).aestronglyMeasurable.congr
        (ae_of_all _ fun s => by simp only [Real.norm_eq_abs, quarter_root_div (abs_nonneg s)])
  have hm : Icc (-2:ℝ) 2 ⊆ Metric.ball (0:ℝ) 3 := by
    intro s hs
    simp only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith [hs.1,hs.2]
  exact (hi.mono_set hm).congr_fun (fun s _ => by
    dsimp only
    rw [Real.norm_eq_abs, quarter_root_div (abs_nonneg s)]) measurableSet_Icc

lemma fullTruncatedHilbert_bound {f : ℝ → ℝ} {C : ℝ} (hf : Integrable f)
    (hsupp : Function.support f ⊆ Icc 0 1) (hC : 0 ≤ C)
    (hmod : ∀ x y, |f x-f y| ≤ C*sqrt (sqrt |x-y|))
    {t ε : ℝ} (ht : t ∈ Icc 0 1) (hε : 0 < ε) :
    |fullTruncatedHilbert f t ε| ≤ C * ∫ s : ℝ, pvMajorant s := by
  let F := fun s => cutReciprocal ε s*f (t+s)
  let B := fun s => f t*((Icc (-2:ℝ) 2).indicator (cutReciprocal ε) s)
  have hF : Integrable F := by
    apply (hf.comp_add_left t).bdd_mul (cutReciprocal_measurable ε).aestronglyMeasurable
    exact ae_of_all _ (cutReciprocal_norm_le hε)
  have hB : Integrable B := (symmetric_cutReciprocal_integrable hε).const_mul _
  have hbound (s : ℝ) : ‖F s-B s‖ ≤ C*pvMajorant s := by
    by_cases hs : s ∈ Icc (-2:ℝ) 2
    · simp only [F, B, pvMajorant, indicator_of_mem hs, Real.norm_eq_abs]
      rw [mul_comm (f t), ← mul_sub, abs_mul]
      by_cases hd : ε ≤ |s|
      · have hs0 : 0 < |s| := hε.trans_le hd
        simp only [cutReciprocal, if_pos hd, abs_inv]
        calc
          _ ≤ |s|⁻¹*(C*sqrt (sqrt |s|)) := by
            apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (abs_nonneg s))
            simpa only [add_sub_cancel_left] using hmod (t+s) t
          _ = _ := by ring
      · simp only [cutReciprocal, if_neg hd, abs_zero, zero_mul]
        positivity
    · have hzero : f (t+s) = 0 := by
        by_contra h
        have hh := hsupp h
        exact hs ⟨by linarith [hh.1,ht.2], by linarith [hh.2,ht.1]⟩
      simp [F, B, pvMajorant, hs, hzero]
  have he : fullTruncatedHilbert f t ε = ∫ s : ℝ, F s-B s := by
    rw [integral_sub hF hB]
    dsimp only [B]
    rw [integral_const_mul, integral_symmetric_cutReciprocal, mul_zero, sub_zero]
    exact fullTruncatedHilbert_translate t ε
  rw [he, ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ s : ℝ, ‖F s-B s‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ s : ℝ, C*pvMajorant s :=
      integral_mono (hF.sub hB).norm (pvMajorant_integrable.const_mul C) hbound
    _ = _ := integral_const_mul _ _

end CriticalFK.P75
