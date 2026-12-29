import CriticalFK.P48SmoothJet
import CriticalFK.P48CutoffApprox

noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P48
open ST2 S01 P10

theorem sphereFunctionJetLp_coe (g : Sphere → ℝ) (hg : SmoothSphereFunction g) :
    (sphereFunctionJetLp g : ℂ → EuclideanSpace ℝ (Fin 3)) =ᵐ[volume] sphereFunctionJet g := by
  have h := smoothSphereFunction_jet_memLp g hg
  rw [sphereFunctionJetLp, dite_eq_left h]
  exact h.coeFn_toLp

theorem jetLp_coe (φ : PlaneTest) :
    (jetLp φ : ℂ → EuclideanSpace ℝ (Fin 3)) =ᵐ[volume] roundJet φ := by
  rw [jetLp, dite_eq_left (roundJet_memLp φ)]
  exact (roundJet_memLp φ).coeFn_toLp

theorem jet_difference_norm_sq (φ : PlaneTest) (g : Sphere → ℝ)
    (hg : SmoothSphereFunction g) (z : ℂ) :
    ‖roundJet φ z - sphereFunctionJet g z‖ ^ 2 =
      ground z * (φ z - g (pt z)) ^ 2 +
      ‖fderiv ℝ (fun w => φ w - g (pt w)) z‖ ^ 2 := by
  have hu : ContDiff ℝ (⊤ : ℕ∞) (fun z => g (pt z)) := hg.2 false
  rw [fderiv_fun_sub (φ.contDiff.differentiable (by simp) z) (hu.differentiable (by simp) z),
    complex_dual_norm_sq, EuclideanSpace.real_norm_sq_eq]
  simp only [roundJet, sphereFunctionJet, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
    PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_succ, sub_apply]
  rw [← mul_sub, mul_pow, Real.sq_sqrt (ground_pos z).le]

theorem jetLp_difference_norm_sq (φ : PlaneTest) (g : Sphere → ℝ)
    (hg : SmoothSphereFunction g)
    (hm : Integrable (fun z => ground z * (φ z - g (pt z)) ^ 2))
    (hD : Integrable (fun z => ‖fderiv ℝ (fun w => φ w - g (pt w)) z‖ ^ 2)) :
    ‖jetLp φ - sphereFunctionJetLp g‖ ^ 2 =
      (∫ z, ground z * (φ z - g (pt z)) ^ 2) +
      ∫ z, ‖fderiv ℝ (fun w => φ w - g (pt w)) z‖ ^ 2 := by
  rw [← integral_add hm hD, ← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (jetLp φ) (sphereFunctionJetLp g),
    jetLp_coe φ, sphereFunctionJetLp_coe g hg] with z hz hφ hg'
  rw [hz]
  simp only [Pi.sub_apply, hφ, hg', real_inner_self_eq_norm_sq]
  exact jet_difference_norm_sq φ g hg z

theorem smoothSphereFunction_jet_mem_hOne (g : Sphere → ℝ) (hg : SmoothSphereFunction g) :
    sphereFunctionJetLp g ∈ hOneSubmodule := by
  let u : ℂ → ℝ := fun z => g (pt z)
  have hu : ContDiff ℝ (⊤ : ℕ∞) u := hg.2 false
  obtain ⟨A, hA⟩ := isCompact_univ.exists_bound_of_continuousOn hg.1.continuousOn
  have hA0 : 0 ≤ A := (norm_nonneg (g pole)).trans (hA pole (mem_univ _))
  have hAb (z : ℂ) : |u z| ≤ A := hA (pt z) (mem_univ _)
  obtain ⟨B, hB0, hB⟩ := sphereFunction_gradient_bound g hg
  have hE : Integrable (fun z => ‖fderiv ℝ u z‖ ^ 2) := by
    apply (integrable_ground.const_mul B).mono'
      ((hu.continuous_fderiv (by simp)).norm.pow 2).aestronglyMeasurable
    exact ae_of_all _ fun z => by
      change ‖‖fderiv ℝ u z‖ ^ 2‖ ≤ _
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hB z
  obtain ⟨cut, hc, hcb, hc1, hDi, hDt⟩ := cutoff_approximation hu hE hA0 hAb
  let φ : ℕ → PlaneTest := fun n =>
    ⟨fun z => cut n z * u z, (hc n).1.mul hu, (hc n).2.1.mul_right, subset_univ _⟩
  let F : ℕ → ℂ → ℝ := fun n z => ground z * (cut n z * u z - u z) ^ 2
  have hFm (n : ℕ) : AEStronglyMeasurable (F n) volume :=
    (ground_continuous.mul ((((hc n).1.continuous.mul hu.continuous).sub hu.continuous).pow 2)).aestronglyMeasurable
  have hFb (n : ℕ) (z : ℂ) : ‖F n z‖ ≤ A ^ 2 * ground z := by
    rw [Real.norm_of_nonneg (show 0 ≤ F n z from
      mul_nonneg (ground_pos z).le (sq_nonneg _))]
    have h01 := hcb n z
    have hv := (sq_le_sq₀ (abs_nonneg _) hA0).mpr (hAb z)
    rw [sq_abs] at hv
    have hsq : (cut n z * u z - u z) ^ 2 ≤ A ^ 2 := by
      have hcut : (cut n z - 1) ^ 2 ≤ 1 := by nlinarith
      have hh := mul_le_mul_of_nonneg_right hcut (sq_nonneg (u z))
      nlinarith
    exact (mul_le_mul_of_nonneg_left hsq (ground_pos z).le).trans_eq (mul_comm _ _)
  have hFi (n : ℕ) : Integrable (F n) :=
    (integrable_ground.const_mul (A ^ 2)).mono' (hFm n) (ae_of_all _ (hFb n))
  have hFt : Tendsto (fun n => ∫ z, F n z) atTop (𝓝 0) := by
    have hp (z : ℂ) : Tendsto (fun n => F n z) atTop (𝓝 0) := by
      obtain ⟨N, hN⟩ := exists_nat_ge ‖z‖
      apply tendsto_congr' _ |>.mpr tendsto_const_nhds
      filter_upwards [eventually_ge_atTop N] with n hn
      simp [F, hc1 n z (hN.trans (Nat.cast_le.mpr hn))]
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
      (fun z => A ^ 2 * ground z) hFm (integrable_ground.const_mul (A ^ 2))
      (fun n => ae_of_all _ (hFb n)) (ae_of_all _ hp)
  have ht : Tendsto (fun n => jetLp (φ n)) atTop (𝓝 (sphereFunctionJetLp g)) := by
    have hn : Tendsto (fun n => ‖jetLp (φ n) - sphereFunctionJetLp g‖ ^ 2) atTop (𝓝 0) := by
      have he (n : ℕ) := jetLp_difference_norm_sq (φ n) g hg (hFi n) (hDi n)
      simp_rw [he]
      have hh := hFt.add hDt
      rw [add_zero] at hh
      exact hh
    have hs := Real.continuous_sqrt.continuousAt.tendsto.comp hn
    rw [tendsto_iff_norm_sub_tendsto_zero]
    change Tendsto (fun n => √(‖jetLp (φ n) - sphereFunctionJetLp g‖ ^ 2)) atTop (𝓝 (√0)) at hs
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hs
  exact (Submodule.isClosed_topologicalClosure (Submodule.span ℝ (range jetLp))).mem_of_tendsto ht
    (Eventually.of_forall fun n => (hOneTest (φ n)).property)

theorem smoothSphereFunction_jet (g : Sphere → ℝ) (hg : SmoothSphereFunction g) :
    MemLp (sphereFunctionJet g) 2 volume ∧ sphereFunctionJetLp g ∈ hOneSubmodule :=
  ⟨smoothSphereFunction_jet_memLp g hg, smoothSphereFunction_jet_mem_hOne g hg⟩

end CriticalFK.P48
