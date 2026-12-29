import CriticalFK.F02Domain
import CriticalFK.F02Coefficients
import CriticalFK.F03Definitions
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

/-! Translation of a sector equivalent in the variable δ=1-z into the
normalization used by the Hankel transfer theorem. -/
noncomputable section
open Complex Filter Set Metric
open scoped Topology
namespace CriticalFK.F02

theorem tendsto_one_sub_sector (R θ : ℝ) :
    Tendsto (fun z : ℂ => 1-z) (atSingularity R θ) (F03.sectorFilter θ) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, ?_⟩
  · simpa only [sub_self, atSingularity] using
      ((show Continuous (fun z : ℂ => 1-z) by fun_prop).tendsto (1 : ℂ)).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact ⟨sub_ne_zero.mpr hz.2.1.symm, hz.2.2⟩

theorem sector_log_normalization {h : ℂ → ℂ} {q : ℂ} {θ : ℝ}
    (hθ : 0 < θ)
    (he : Asymptotics.IsEquivalent (F03.sectorFilter θ) h
      (fun δ => q/(δ*Complex.log (1/δ)^2))) :
    Tendsto (fun δ => h δ*δ*Complex.log δ^2) (F03.sectorFilter θ) (𝓝 q) := by
  have hn : ∀ᶠ δ in F03.sectorFilter θ, ‖δ‖ < 1 := by
    exact Filter.mem_of_superset
      (nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1)))
      (fun z hz => by simpa only [mem_ball, dist_zero_right, mem_setOf_eq] using hz)
  have hm : Tendsto (fun δ : ℂ => (q/(δ*Complex.log (1/δ)^2)) *
      (δ*Complex.log δ^2)) (F03.sectorFilter θ) (𝓝 q) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin, hn] with δ hδ hd
    have ha : δ.arg ≠ Real.pi := by
      intro hh
      have hh' := hδ.2
      rw [hh, abs_of_pos Real.pi_pos] at hh'
      linarith
    have hl : Complex.log δ ≠ 0 := by
      intro hh
      have hr := congrArg Complex.re hh
      rw [log_re, zero_re] at hr
      have hh' := Real.log_neg (norm_pos_iff.mpr hδ.1) hd
      linarith
    rw [one_div, Complex.log_inv _ ha, neg_sq]
    exact (div_mul_cancel₀ q (mul_ne_zero hδ.1 (pow_ne_zero _ hl))).symm
  have hh := he.mul (Asymptotics.IsEquivalent.refl
    (u := fun δ : ℂ => δ*Complex.log δ^2) (l := F03.sectorFilter θ))
  have ht := hh.symm.tendsto_nhds hm
  change Tendsto (fun δ => h δ*(δ*Complex.log δ^2)) _ _ at ht
  simpa only [mul_assoc] using ht

theorem reflected_second_derivative (H : ℂ → ℂ) (z : ℂ) :
    deriv (deriv (fun w => H (1-w))) z = deriv (deriv H) (1-z) := by
  simpa only [iteratedDeriv_succ, iteratedDeriv_zero, neg_one_sq, one_smul] using
    congrFun (iteratedDeriv_comp_const_sub 2 H 1) z

theorem local_reflected_second_derivative {F H : ℂ → ℂ} {R θ δ : ℝ}
    (hθ : 0 < θ)
    (he : ∀ z ∈ deltaDomain R θ, ‖1-z‖ < δ → F z = H (1-z))
    {z : ℂ} (hz : z ∈ deltaDomain R θ) (hd : ‖1-z‖ < δ) :
    deriv (deriv F) z = deriv (deriv H) (1-z) := by
  have hn : F =ᶠ[𝓝 z] (fun w => H (1-w)) := by
    filter_upwards [(isOpen_deltaDomain hθ).mem_nhds hz,
      ((continuous_const.sub continuous_id).norm.continuousAt.eventually
        (gt_mem_nhds hd))] with w hw hdw
    exact he w hw hdw
  have hh := Filter.EventuallyEq.iteratedDeriv_eq 2 hn
  simp only [iteratedDeriv_succ, iteratedDeriv_zero] at hh
  exact hh.trans (reflected_second_derivative H z)

theorem continued_second_derivative_limit {F H : ℂ → ℂ} {q : ℂ} {R θ δ : ℝ}
    (hθ : 0 < θ) (hδ : 0 < δ)
    (he : ∀ z ∈ deltaDomain R θ, ‖1-z‖ < δ → F z = H (1-z))
    (hasym : Asymptotics.IsEquivalent (F03.sectorFilter θ) (deriv (deriv H))
      (fun w => q/(w*Complex.log (1/w)^2))) :
    Tendsto (fun z => deriv (deriv F) z*(1-z)*Complex.log (1-z)^2)
      (atSingularity R θ) (𝓝 q) := by
  have hh := (sector_log_normalization hθ hasym).comp (tendsto_one_sub_sector R θ)
  apply hh.congr'
  have hn : ∀ᶠ z in atSingularity R θ, ‖1-z‖ < δ := by
    have ht : Tendsto (fun z : ℂ => ‖1-z‖) (atSingularity R θ) (𝓝 0) := by
      simpa only [sub_self, norm_zero, atSingularity] using
        ((show Continuous (fun z : ℂ => ‖1-z‖) by fun_prop).tendsto (1 : ℂ)).mono_left nhdsWithin_le_nhds
    exact ht.eventually (gt_mem_nhds hδ)
  filter_upwards [self_mem_nhdsWithin, hn] with z hz hd
  dsimp only [Function.comp_def]
  rw [local_reflected_second_derivative hθ he hz hd]

end CriticalFK.F02
