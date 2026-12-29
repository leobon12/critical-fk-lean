import CriticalFK.F03MomentContinuationDerivatives
import CriticalFK.F03InversePositive

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology

namespace CriticalFK.F03

lemma singularInverse_endpoint_ratio {A B q δ : ℝ}
    (hA : 0 < A) (hAB : A < B) (hq : 0 < q)
    (hmean : moment A B 1 = q) (hnorm : q^2 - A * B * moment A B (-1)^2 = 8)
    (hδ : δ < 1) (hqeq : q^2 = 8 / (1 - δ))
    (hr : InverseRoot (δ : ℂ) (singularInverse (δ : ℂ)))
    (hσ : (singularInverse (δ : ℂ)).im = 0 ∧
      0 < (singularInverse (δ : ℂ)).re ∧ (singularInverse (δ : ℂ)).re < 1) :
    singularInverse (δ : ℂ) = ((A / B : ℝ) : ℂ) := by
  have he : singularInverse (δ : ℂ) = ((singularInverse (δ : ℂ)).re : ℂ) := by
    apply Complex.ext <;> simp only [Complex.ofReal_re, Complex.ofReal_im, hσ.1]
  have hreal : realDelta ((singularInverse (δ : ℂ)).re) = δ := by
    apply Complex.ofReal_injective
    rw [← deltaOfSigma_ofReal hσ.2.1.le, ← he, hr.map_eq]
  have hB := hA.trans hAB
  have hx : A / B ∈ Ioo 0 1 := ⟨div_pos hA hB, (div_lt_one hB).mpr hAB⟩
  have hparam := (elliptic_equations hA hAB hq hmean hnorm).2
  change 1 - 8 / q^2 = realDelta (A / B) at hparam
  have hd : 1 - 8 / q^2 = δ := by
    rw [hqeq]
    field_simp
    ring
  rw [hd] at hparam
  have hxσ := realDelta_strictMono.injOn hσ.2 hx (hreal.trans hparam)
  rw [he, hxσ]

lemma momentContinuation_real {A B q δ : ℝ}
    (hA : 0 < A) (hAB : A < B) (hq : 0 < q)
    (hmean : moment A B 1 = q) (hnorm : q^2 - A * B * moment A B (-1)^2 = 8)
    (hδ : δ < 1) (hqeq : q^2 = 8 / (1 - δ))
    (hr : InverseRoot (δ : ℂ) (singularInverse (δ : ℂ)))
    (hσ : (singularInverse (δ : ℂ)).im = 0 ∧
      0 < (singularInverse (δ : ℂ)).re ∧ (singularInverse (δ : ℂ)).re < 1) :
    momentContinuation (δ : ℂ) = (diskMoment A B q 2 : ℂ) := by
  have hB := hA.trans hAB
  have hx : A / B ∈ Ioo 0 1 := ⟨div_pos hA hB, (div_lt_one hB).mpr hAB⟩
  have hp : (Jplus (A / B) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (real_elliptic_positivity hx).1.ne'
  have he := singularInverse_endpoint_ratio hA hAB hq hmean hnorm hδ hqeq hr hσ
  have hqC : (q : ℂ)^2 = 8 / (1 - (δ : ℂ)) := by exact_mod_cast hqeq
  have h1 : 1 - (δ : ℂ) ≠ 0 := by exact_mod_cast (sub_pos.mpr hδ).ne'
  rw [momentContinuation, secondMomentCandidate, he,
    complexJplus_ofReal hx.1.le, complexJminus_ofReal hx.1.le,
    disk_second_elliptic_formula hA hAB hmean hnorm]
  push_cast
  rw [show (q : ℂ)^4 = ((q : ℂ)^2)^2 by ring, hqC]
  field_simp [hp, h1]
  ring

lemma real_parameter_square {δ : ℝ} (hδ : δ < 1) :
    (cStar / sqrt (1 - δ))^2 = 8 / (1 - δ) := by
  rw [div_pow, sq_sqrt (sub_pos.mpr hδ).le]
  congr 1
  exact sq_sqrt (by norm_num)

lemma real_parameter_interval {s : ℝ} (hs : cStar < s) :
    ∃ R : ℝ, 0 < R ∧ ∀ δ : ℝ, 0 < δ → δ < R →
      δ < 1 ∧ cStar / sqrt (1 - δ) ∈ Ioo cStar s := by
  have hc : ContinuousAt (fun δ : ℝ => cStar / sqrt (1 - δ)) 0 :=
    continuousAt_const.div (continuous_sqrt.continuousAt.comp
      (continuousAt_const.sub continuousAt_id)) (by norm_num)
  have hupper : ∀ᶠ δ : ℝ in 𝓝 0, cStar / sqrt (1 - δ) < s := by
    have hl : Tendsto (fun δ : ℝ => cStar / sqrt (1 - δ)) (𝓝 0) (𝓝 cStar) := by
      simpa only [sub_zero, sqrt_one, div_one] using hc.tendsto
    exact hl.eventually (gt_mem_nhds hs)
  have hall : ∀ᶠ δ : ℝ in 𝓝 0, δ < 1 ∧ cStar / sqrt (1 - δ) < s :=
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)).and hupper
  obtain ⟨R, hR, hb⟩ := Metric.mem_nhds_iff.mp hall
  refine ⟨R, hR, fun δ hδ hδR => ?_⟩
  have hh := hb (show δ ∈ Metric.ball 0 R by
    simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hδ] using hδR)
  refine ⟨hh.1, ?_, hh.2⟩
  have hroot : 0 < sqrt (1 - δ) := sqrt_pos.mpr (sub_pos.mpr hh.1)
  have hrootlt : sqrt (1 - δ) < 1 := by
    nlinarith [sq_sqrt (sub_pos.mpr hh.1).le]
  apply (lt_div_iff₀ hroot).mpr
  have hstar : 0 < cStar := sqrt_pos.mpr (by norm_num)
  nlinarith

end CriticalFK.F03
