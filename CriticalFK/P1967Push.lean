import CriticalFK.P231Point
import CriticalFK.P230Valid
import CriticalFK.P639Trans

/-! P1967, part 2: the cut-off tests, pushed through a conformal map, are again tests of height 1, slope 1/ε and radius ε. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped NNReal ENNReal Classical
namespace CriticalFK.P1967
open ST2 S11

/-- **The pushed tests.** f is conformal on the disk, Θ ε is the push of the test `χ((z - z₀)/ε) φ z`. -/
theorem push_shape {f : ℂ → ℂ} (cf : Conf f dWin ⊤) {z₀ : ℂ} (hz : z₀ ∈ points dWin) (φ : Test dWin) {χ : ℂ → ℝ} (hχ : smooth χ)
    (hc : HasCompactSupport χ) {θ : ℝ → Test dWin} (hθ : ∀ ε z, θ ε z = χ ((ε⁻¹ : ℝ) • (z - z₀)) * φ z) {Θ : ℝ → PlaneTest}
    (hΘ : ∀ ε, Lib.N21_2Fin.IsPush f dWin (θ ε) (Θ ε)) :
    ∃ C₀ C₁ L : ℝ, 0 ≤ L ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε ≤ 1 ∧ (∀ w, |dividedTest (Θ ε) w| ≤ C₀) ∧
      (∀ w, ‖fderiv ℝ (fun w => dividedTest (Θ ε) w) w‖ ≤ C₁ / ε) ∧ ∀ w, w ∉ Metric.closedBall (f z₀) (L * ε) → dividedTest (Θ ε) w = 0 := by
  obtain ⟨ψ, hψ, sψ⟩ := Lib.N21_2Fin.exists_push cf.diff cf.inj cf.maps φ
  let G : PlaneTest := dividedTest ψ
  let g : ℂ → ℂ := Function.invFunOn f (points dWin)
  let W : Set ℂ := f '' points dWin
  have oW : IsOpen W := QuantumZipper.CA.isOpen_image_of_injOn dWin.isOpen cf.diff cf.inj dWin.isOpen Subset.rfl
  have hg : ∀ w ∈ W, g w ∈ points dWin ∧ f (g w) = w := fun w hw => ⟨Function.invFunOn_mem hw, Function.invFunOn_eq hw⟩
  have dg : DifferentiableOn ℂ g W := Lib.N79_1Ring.differentiableOn_invFunOn dWin.isOpen cf.diff cf.inj
  have hG0 : ∀ w, w ∉ W → G w = 0 := fun w hw => by
    change dividedTest ψ w = 0
    rw [dividedTest_apply, hψ.off w hw, zero_div]
  -- the pushed test
  have hT : ∀ ε w, dividedTest (Θ ε) w = χ ((ε⁻¹ : ℝ) • (g w - z₀)) * G w := fun ε w => by
    change _ = _ * dividedTest ψ w
    rw [dividedTest_apply, dividedTest_apply, ← mul_div_assoc]
    congr 1
    by_cases hw : w ∈ W
    · obtain ⟨h1, h2⟩ := hg w hw
      refine mul_right_cancel₀ (Lib.N21_2Fin.deriv_ne_of_conf cf.diff cf.inj h1) ?_
      have h3 := (hΘ ε).val _ h1
      have h4 := hψ.val _ h1
      rw [h2] at h3 h4
      rw [h3, hθ, mul_assoc, h4]
    · rw [(hΘ ε).off w hw, hψ.off w hw, mul_zero]
  have sG : tsupport (G : ℂ → ℝ) ⊆ W := by
    have h1 : tsupport (G : ℂ → ℝ) ⊆ tsupport (ψ : ℂ → ℝ) := closure_mono fun w hw h0 => hw (by
      change dividedTest ψ w = 0
      rw [dividedTest_apply, h0, zero_div])
    exact h1.trans (sψ.trans (image_mono φ.tsupport_subset))
  have kG : IsCompact (tsupport (G : ℂ → ℝ)) := G.hasCompactSupport
  -- constants
  obtain ⟨A, hA⟩ := hc.exists_bound_of_continuous hχ.continuous
  obtain ⟨A', hA'⟩ := (hc.fderiv (𝕜 := ℝ)).exists_bound_of_continuous (hχ.continuous_fderiv (by simp))
  obtain ⟨E, hE⟩ := G.hasCompactSupport.exists_bound_of_continuous G.continuous
  obtain ⟨E', hE'⟩ := (G.hasCompactSupport.fderiv (𝕜 := ℝ)).exists_bound_of_continuous (G.contDiff.continuous_fderiv (by simp))
  obtain ⟨K, hK⟩ := kG.exists_bound_of_continuousOn ((dg.deriv oW).continuousOn.mono sG)
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  have hA'0 : 0 ≤ A' := (norm_nonneg _).trans (hA' 0)
  have hE0 : 0 ≤ E := (norm_nonneg _).trans (hE 0)
  have hE'0 : 0 ≤ E' := (norm_nonneg _).trans (hE' 0)
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall (0 : ℂ)
  have hL := ((cf.diff.differentiableAt (dWin.isOpen.mem_nhds hz)).isBigO_sub).exists_pos
  obtain ⟨L, hL0, hL⟩ := hL
  obtain ⟨δ, hδ, hLδ⟩ := Metric.eventually_nhds_iff_ball.1 hL.bound
  refine ⟨A * E, A * E' + E * (A' * |K|), L * |R|, by positivity, ?_⟩
  have small : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε * |R| < δ := by
    have : Tendsto (fun ε : ℝ => ε * |R|) (𝓝[>] 0) (𝓝 (0 * |R|)) := (tendsto_id.mono_left nhdsWithin_le_nhds).mul_const _
    rw [zero_mul] at this
    exact this.eventually (gt_mem_nhds hδ)
  filter_upwards [small, self_mem_nhdsWithin, Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with ε h1 (h2 : 0 < ε) h3
  refine ⟨h2, h3.2, fun w => ?_, fun w => ?_, fun w hw => ?_⟩
  · rw [hT, abs_mul]
    exact mul_le_mul (hA _) (hE w) (abs_nonneg _) hA0
  · have hpos : 0 ≤ (A * E' + E * (A' * |K|)) / ε := by positivity
    by_cases hw : w ∈ tsupport (G : ℂ → ℝ)
    swap
    · have h4 : (fun w => dividedTest (Θ ε) w) =ᶠ[𝓝 w] fun _ => (0 : ℝ) := by
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hw] with v hv
        rw [hT, image_eq_zero_of_notMem_tsupport hv, mul_zero]
      rw [h4.fderiv_eq]; simpa using hpos
    have d1 : HasFDerivAt g ((ContinuousLinearMap.toSpanSingleton ℂ (deriv g w)).restrictScalars ℝ) w :=
      (dg.differentiableAt (oW.mem_nhds (sG hw))).hasDerivAt.hasFDerivAt.restrictScalars ℝ
    have d2 : HasFDerivAt (fun v => (ε⁻¹ : ℝ) • (g v - z₀)) ((ε⁻¹ : ℝ) • (ContinuousLinearMap.toSpanSingleton ℂ (deriv g w)).restrictScalars ℝ) w :=
      (d1.sub_const z₀).const_smul (ε⁻¹ : ℝ)
    have d3 : HasFDerivAt χ (fderiv ℝ χ ((ε⁻¹ : ℝ) • (g w - z₀))) ((ε⁻¹ : ℝ) • (g w - z₀)) :=
      (hχ.differentiable (by simp) _).hasFDerivAt
    have d4 : HasFDerivAt (fun v => G v) (fderiv ℝ (fun v => G v) w) w := (G.contDiff.differentiable (by simp) _).hasFDerivAt
    have d5 := (d3.comp w d2).mul d4
    have e : (fun w => dividedTest (Θ ε) w) = (χ ∘ fun v => (ε⁻¹ : ℝ) • (g v - z₀)) * fun v => G v := funext fun v => hT ε v
    rw [e, d5.fderiv]
    have b1 : ‖(ContinuousLinearMap.toSpanSingleton ℂ (deriv g w)).restrictScalars ℝ‖ ≤ |K| := by
      refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun v => ?_
      change ‖v • deriv g w‖ ≤ _
      rw [norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_right ((hK w hw).trans (le_abs_self _)) (norm_nonneg _)
    have b2 : ‖(fderiv ℝ χ ((ε⁻¹ : ℝ) • (g w - z₀))).comp ((ε⁻¹ : ℝ) • (ContinuousLinearMap.toSpanSingleton ℂ (deriv g w)).restrictScalars ℝ)‖ ≤
        A' * (ε⁻¹ * |K|) := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hA' _) ?_ (norm_nonneg _) hA'0)
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 h2.le)]
      exact mul_le_mul_of_nonneg_left b1 (inv_nonneg.2 h2.le)
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul]
    have b3 := mul_le_mul (hA ((ε⁻¹ : ℝ) • (g w - z₀))) (hE' w) (norm_nonneg _) hA0
    have b4 := mul_le_mul (hE w) b2 (norm_nonneg _) hE0
    refine (add_le_add b3 b4).trans ?_
    rw [add_div]
    refine add_le_add ((le_div_iff₀ h2).2 (mul_le_of_le_one_right (by positivity) h3.2)) (le_of_eq ?_)
    field_simp
  · rw [hT]
    by_cases hw' : w ∈ W
    swap
    · rw [hG0 w hw', mul_zero]
    obtain ⟨a1, a2⟩ := hg w hw'
    have h0 : χ ((ε⁻¹ : ℝ) • (g w - z₀)) = 0 := by
      refine image_eq_zero_of_notMem_tsupport fun ht => hw ?_
      have h5 := mem_closedBall_zero_iff.1 (hR ht)
      rw [norm_smul, norm_inv, Real.norm_of_nonneg h2.le, inv_mul_le_iff₀ h2] at h5
      have h6 : ‖g w - z₀‖ ≤ ε * |R| := h5.trans (mul_le_mul_of_nonneg_left (le_abs_self _) h2.le)
      have h7 := hLδ (g w) (by rw [Metric.mem_ball, dist_eq_norm]; exact h6.trans_lt h1)
      rw [a2] at h7
      rw [Metric.mem_closedBall, dist_eq_norm]
      calc _ ≤ L * ‖g w - z₀‖ := h7
        _ ≤ L * (ε * |R|) := mul_le_mul_of_nonneg_left h6 hL0.le
        _ = _ := by ring
    rw [h0, zero_mul]

/-- Integrals against the cut-off tests tend to 0. -/
theorem cut_integral {z₀ : ℂ} (φ : Test dWin) {χ : ℂ → ℝ} (hχ : smooth χ) (hc : HasCompactSupport χ) {θ : ℝ → Test dWin}
    (hθ : ∀ ε z, θ ε z = χ ((ε⁻¹ : ℝ) • (z - z₀)) * φ z) {a : ℂ → ℝ} (ha : ContinuousOn a (points dWin)) :
    Tendsto (fun ε : ℝ => ∫ z, a z * θ ε z) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hχ.continuous
  have h2 : Tendsto (fun ε : ℝ => ∫ z, a z * θ ε z) (𝓝[>] 0) (𝓝 (∫ _ : ℂ, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z => M * ‖a z * φ z‖) ?_ ?_
      ((Lib.N21_2Fin.integrable_mul_test ha φ).norm.const_mul M) ?_
    · exact Eventually.of_forall fun ε => (Lib.N21_2Fin.integrable_mul_test ha (θ ε)).aestronglyMeasurable
    · refine Eventually.of_forall fun ε => ae_of_all _ fun z => ?_
      rw [hθ, mul_left_comm, norm_mul]
      exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)
    · filter_upwards [compl_mem_ae_iff.2 (measure_singleton z₀)] with z hz
      have hz' : 0 < ‖z - z₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hz)
      obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall (0 : ℂ)
      refine tendsto_const_nhds.congr' ?_
      have hp : 0 < ‖z - z₀‖ / (|R| + 1) := div_pos hz' (by positivity)
      filter_upwards [Ioo_mem_nhdsGT hp] with ε hε
      have h0 : χ ((ε⁻¹ : ℝ) • (z - z₀)) = 0 := by
        refine image_eq_zero_of_notMem_tsupport fun hm => ?_
        have h3 := mem_closedBall_zero_iff.1 (hR hm)
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hε.1.le, inv_mul_le_iff₀ hε.1] at h3
        have h4 := (lt_div_iff₀ (by positivity : (0 : ℝ) < |R| + 1)).1 hε.2
        nlinarith [le_abs_self R, hε.1]
      rw [hθ, h0, zero_mul, mul_zero]
  rwa [integral_zero] at h2

end CriticalFK.P1967
