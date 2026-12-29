import CriticalFK.F02ContourData

/-! Uniform bounds for the normalized rays and indentation, and exponential
decay for the outer arc. -/

noncomputable section
open Complex Filter Asymptotics Set MeasureTheory
open scoped Topology Interval
namespace CriticalFK.F02
namespace TransferData
variable {f : ℂ → ℂ} {R θ α β : ℝ} (d : TransferData f R θ α β)

def envelope (t : ℝ) : ℝ :=
  (d.C * (1+Real.pi)^|β|) * (t^(|α|+|β|)*Real.exp (-Real.cos d.ψ*t/2))

theorem envelope_integrable : IntegrableOn d.envelope (Ioi 1) :=
  (integrable_hankel_envelope α β d.cos_pos).const_mul _

theorem envelope_nonneg {t : ℝ} (ht : t ∈ Ioi 1) : 0 ≤ d.envelope t := by
  dsimp [envelope]
  have ht0 : 0 ≤ t := (zero_lt_one.trans ht).le
  have hC := d.hC
  positivity

theorem ray_bound {φ : ℝ} (hφ : φ = d.ψ ∨ φ = 2*Real.pi-d.ψ) :
    ∀ᶠ n in atTop, ‖d.rayTerm φ n / (coefficientScale α β n : ℂ)‖ ≤
      ∫ t in Ioi (1 : ℝ), d.envelope t := by
  filter_upwards [d.eventually_radius, d.ray_normalized hφ] with n hn he
  rw [he]
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  apply norm_intervalIntegral_le_integral_Ioi
    (by nlinarith [(div_lt_iff₀ hn0).mp hn.2]) d.envelope_integrable
    (fun t ht => d.envelope_nonneg ht)
  intro t ht
  exact local_rescaled_ray_bound d.hθ d.hψ d.hψ' d.haSmall d.hC d.houter hφ
    d.bound (by omega) ⟨ht.1.le, ht.2⟩

theorem ray_isBigO {φ : ℝ} (hφ : φ = d.ψ ∨ φ = 2*Real.pi-d.ψ) :
    d.rayTerm φ =O[atTop] coefficientScale α β :=
  isBigO_of_normalized_bound (d.ray_bound hφ)

theorem inner_bound : ∀ᶠ n in atTop,
    ‖d.innerTerm n / (coefficientScale α β n : ℂ)‖ ≤
      (d.C*(1+Real.pi)^|β| * Real.exp 4)*|2*Real.pi-d.ψ-d.ψ| := by
  filter_upwards [d.eventually_radius, d.inner_normalized] with n hn he
  rw [he, norm_mul, norm_I, one_mul]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro t ht
  exact local_rescaled_inner_bound d.hθ d.hψ d.hψ' d.haSmall d.hC d.houter
    d.bound hn.1 hn.2.le (uIoc_subset_uIcc ht)

theorem inner_isBigO : d.innerTerm =O[atTop] coefficientScale α β :=
  isBigO_of_normalized_bound d.inner_bound

theorem outer_normalized_limit :
    Tendsto (fun n => d.outerTerm n / (coefficientScale α β n : ℂ)) atTop (𝓝 0) := by
  let A := 1 + polarPoint d.a d.ψ
  have hr : 1 < ‖A‖ := outer_endpoint_norm_gt_one d.ha (d.hθ.trans d.hψ) d.hψ'
  have harg := outer_endpoint_arg_bounds d.ha (d.hθ.trans d.hψ) d.hψ'
  have huv : arg A ≤ 2*Real.pi-arg A := by dsimp [A]; linarith [harg.2, Real.pi_pos]
  have hc : ContinuousOn (fun t : ℝ => f (polarPoint ‖A‖ t))
      (Icc (arg A) (2*Real.pi-arg A)) := by
    apply d.analytic.continuousOn.comp (by unfold polarPoint; fun_prop)
    intro t ht
    exact outer_arc_mem_deltaDomain d.hθ d.hψ d.hψ' d.ha d.houter ht
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hbound (n : ℕ) : ‖d.outerTerm n‖ ≤ M * |2*Real.pi-arg A-arg A| / ‖A‖^n := by
    apply outer_arc_kernel_bound (zero_lt_one.trans hr)
    intro t ht
    apply hM t
    rw [uIoc_of_le huv] at ht
    exact ⟨ht.1.le, ht.2⟩
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hl := (geometric_div_coefficientScale_limit α β hr).const_mul
    (M * |2*Real.pi-arg A-arg A|)
  simp only [mul_zero] at hl
  apply squeeze_zero' (Filter.Eventually.of_forall (fun _ => norm_nonneg _)) _ hl
  filter_upwards [coefficientScale_eventually_pos α β] with n hn
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn]
  calc
    _ ≤ (M * |2*Real.pi-arg A-arg A| / ‖A‖^n) / coefficientScale α β n :=
      div_le_div_of_nonneg_right (hbound n) hn.le
    _ = _ := by ring

theorem outer_isLittleO : d.outerTerm =o[atTop] coefficientScale α β :=
  isLittleO_of_normalized_limit_zero d.outer_normalized_limit

end TransferData

theorem transfer_bigO {f : ℂ → ℂ} {R θ α β : ℝ}
    (hR : 1 < R) (hθ : 0 < θ) (hθ' : θ < Real.pi / 2)
    (hf : DifferentiableOn ℂ f (deltaDomain R θ))
    (h : f =O[atSingularity R θ] singularModel α β) :
    coefficient f =O[atTop] coefficientScale α β := by
  obtain ⟨d⟩ := exists_transferData hR hθ hθ' hf h
  have hh := (((d.outer_isLittleO.isBigO.sub (d.ray_isBigO (Or.inr rfl))).sub
    d.inner_isBigO).add (d.ray_isBigO (Or.inl rfl))).const_mul_left ((2*Real.pi*I)⁻¹)
  exact hh.congr' (Filter.EventuallyEq.symm d.coefficient_eq) Filter.EventuallyEq.rfl

end CriticalFK.F02
