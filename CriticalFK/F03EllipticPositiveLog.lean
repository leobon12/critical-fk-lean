import CriticalFK.F03EllipticDerivativeLimit
import CriticalFK.F03DerivativeGrowth

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology

namespace CriticalFK.F03

lemma ofReal_pos_mem_sector {ε r : ℝ} (hεπ : ε < π) (hr : 0 < r) :
    (r : ℂ) ∈ slitSector ε := by
  refine ⟨Complex.ofReal_ne_zero.mpr hr.ne', ?_⟩
  rw [Complex.arg_ofReal_of_nonneg hr.le, abs_zero]
  linarith

lemma exp_neg_tendsto_sector {ε : ℝ} (hεπ : ε < π) :
    Tendsto (fun x : ℝ => (exp (-x) : ℂ)) atTop (sectorFilter ε) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · exact Complex.continuous_ofReal.continuousAt.tendsto.comp
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
  · exact Eventually.of_forall (fun x => ofReal_pos_mem_sector hεπ (exp_pos _))

lemma complexJminus_exp_neg_log_limit :
    Tendsto (fun x : ℝ => complexJminus (exp (-x) : ℂ) / (x : ℂ)) atTop (𝓝 (1 / (π : ℂ))) := by
  let f : ℝ → ℂ := fun x => complexJminus (exp (-x) : ℂ)
  let d : ℝ → ℂ := fun x => -((exp (-x) : ℂ) * deriv complexJminus (exp (-x) : ℂ))
  have hd : ∀ x, HasDerivAt f (d x) x := by
    intro x
    have hs : (exp (-x) : ℂ) ∈ Complex.slitPlane :=
      slitSector_subset_slitPlane (by positivity : (0 : ℝ) < π / 2)
        (ofReal_pos_mem_sector (by linarith [pi_pos] : π / 2 < π) (exp_pos _))
    have h := ((complexJminus_hasDerivAt hs).differentiableAt.hasDerivAt).scomp x
      ((((hasDerivAt_id x).neg).exp).ofReal_comp)
    convert! h using 1
    simp only [smul_eq_mul, id_eq, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_one]
    dsimp [d]
    ring
  have hl : Tendsto d atTop (𝓝 (1 / (π : ℂ))) := by
    have h := (sigma_complexJminus_deriv_tendsto (by positivity : (0 : ℝ) < π / 2)
      (by linarith [pi_pos] : π / 2 < π)).comp
      (exp_neg_tendsto_sector (by linarith [pi_pos] : π / 2 < π))
    simpa only [d, Function.comp_def, neg_div, neg_neg] using h.neg
  exact tendsto_div_of_derivative_tendsto (Eventually.of_forall hd) hl

lemma complexJminus_positive_log_limit :
    Tendsto (fun r : ℝ => complexJminus (r : ℂ) / (Real.log (1 / r) : ℂ))
      (𝓝[>] 0) (𝓝 (1 / (π : ℂ))) := by
  have hlog : Tendsto (fun r : ℝ => -log r) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have h := complexJminus_exp_neg_log_limit.comp hlog
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  change 0 < r at hr
  simp only [Function.comp_def, neg_neg, Real.exp_log hr, one_div, Real.log_inv, Complex.ofReal_neg]

end CriticalFK.F03
