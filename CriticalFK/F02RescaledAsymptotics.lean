import CriticalFK.F02ContourLimits
import CriticalFK.F02ModelLimit

/-! Local O/o hypotheses yield the pointwise rescaled limits needed on the
Hankel contour. No uniformity beyond the stated approach filter is assumed. -/

noncomputable section
open Complex Filter Asymptotics Set MeasureTheory
open scoped Topology
namespace CriticalFK.F02

theorem rescaled_point_tendsto (w : ℂ) :
    Tendsto (fun n : ℕ => 1+w/n) atTop (𝓝 (1 : ℂ)) := by
  have hzero : Tendsto (fun n : ℕ => (n : ℂ)⁻¹) atTop (𝓝 (0 : ℂ)) := by
    simpa only [one_div] using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℂ))
  simpa only [div_eq_mul_inv, mul_zero, add_zero] using
    tendsto_const_nhds.add (hzero.const_mul w)

namespace TransferData
variable {f : ℂ → ℂ} {R θ α β : ℝ} (d : TransferData f R θ α β)

theorem scaled_point_tendsto_singularity {r φ : ℝ} (hr : 0 < r)
    (hφ : φ ∈ Icc d.ψ (2*Real.pi-d.ψ)) :
    Tendsto (fun n : ℕ => 1+polarPoint r φ/n) atTop (atSingularity R θ) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨rescaled_point_tendsto _, ?_⟩
  have ht : Tendsto (fun n : ℕ => r/(n : ℝ)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0, ht.eventually (gt_mem_nhds d.ha)] with n hn hna
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn
  have he : 1+polarPoint r φ/(n : ℂ) = 1+polarPoint (r/n) φ := by
    simp only [polarPoint, ofReal_div, ofReal_natCast]; ring
  rw [he]
  exact one_add_polarPoint_mem_deltaDomain d.hθ d.hψ d.hψ' (div_pos hr hn0)
    hna.le d.houter hφ

end TransferData

theorem littleO_rescaledValue_limit {f : ℂ → ℂ} {R θ α β : ℝ} {w : ℂ}
    (hw : w ≠ 0)
    (hpath : Tendsto (fun n : ℕ => 1+w/n) atTop (atSingularity R θ))
    (h : f =o[atSingularity R θ] singularModel α β) :
    Tendsto (fun n => rescaledValue f α β n w) atTop (𝓝 0) := by
  have hs : ∀ᶠ n : ℕ in atTop, (singularityScale α β n : ℂ) = 0 →
      singularModel α β (1+w/n) = 0 := by
    filter_upwards [eventually_gt_atTop 1] with n hn
    exact fun hz => False.elim ((ofReal_ne_zero.mpr
      (singularityScale_pos α β (by exact_mod_cast hn)).ne') hz)
  have hm := isBigO_of_div_tendsto_nhds hs _ (singularModel_scaled_limit α β hw)
  exact ((h.comp_tendsto hpath).trans_isBigO hm).tendsto_div_nhds_zero

theorem power_log_rescaledValue_limit {f : ℂ → ℂ} {R θ α β : ℝ} {w c : ℂ}
    (hw : w ≠ 0)
    (hpath : Tendsto (fun n : ℕ => 1+w/n) atTop (atSingularity R θ))
    (h : (fun z => f z-c*singularModel α β z) =o[atSingularity R θ] singularModel α β) :
    Tendsto (fun n => rescaledValue f α β n w) atTop (𝓝 (c*(-w)^(α : ℂ))) := by
  have hh := (littleO_rescaledValue_limit hw hpath h).add
    ((singularModel_scaled_limit α β hw).const_mul c)
  simp only [zero_add] at hh
  convert! hh using 1
  funext n
  dsimp only [rescaledValue]
  ring

theorem hankelFunctional_zero (ψ : ℝ) : hankelFunctional (fun _ => 0) ψ = 0 := by
  simp [hankelFunctional, rayFunctional, innerFunctional]

theorem hankelFunctional_const_mul (g : ℂ → ℂ) (c : ℂ) (ψ : ℝ) :
    hankelFunctional (fun w => c*g w) ψ = c*hankelFunctional g ψ := by
  have hr (φ : ℝ) : rayFunctional (fun w => c*g w) φ = c*rayFunctional g φ := by
    simp only [rayFunctional, show ∀ u v q : ℂ, u*(c*v)*q = c*(u*v*q) by intros; ring,
      integral_const_mul]
  have hi : innerFunctional (fun w => c*g w) ψ = c*innerFunctional g ψ := by
    simp only [innerFunctional, show ∀ u v q : ℂ, u*(c*v)*q = c*(u*v*q) by intros; ring,
      intervalIntegral.integral_const_mul]
    ring
  simp only [hankelFunctional, hr, hi]
  ring

theorem transfer_littleO {f : ℂ → ℂ} {R θ α β : ℝ}
    (hR : 1 < R) (hθ : 0 < θ) (hθ' : θ < Real.pi / 2)
    (hf : DifferentiableOn ℂ f (deltaDomain R θ))
    (h : f =o[atSingularity R θ] singularModel α β) :
    coefficient f =o[atTop] coefficientScale α β := by
  obtain ⟨d⟩ := exists_transferData hR hθ hθ' hf h.isBigO
  have hl : HasRescaledLimit f α β d.ψ (fun _ => 0) := by
    intro r hr φ hφ
    have hr0 : 0 < r := zero_lt_one.trans_le hr
    apply littleO_rescaledValue_limit _ (d.scaled_point_tendsto_singularity hr0 hφ) h
    exact norm_pos_iff.mp (by rw [norm_polarPoint hr0.le]; exact hr0)
  apply isLittleO_of_normalized_limit_zero
  simpa only [hankelFunctional_zero] using d.coefficient_normalized_limit hl

end CriticalFK.F02
