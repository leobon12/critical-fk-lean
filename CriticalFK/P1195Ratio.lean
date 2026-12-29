import CriticalFK.P1195Prof

/-! P1195: a conformal map across the circle multiplies the distance to the circle by a
continuous positive function. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory Metric IGBlueprint
open scoped Classical ContDiff
namespace CriticalFK.P1195
open S10 P205 P1194

/-- The quotient of the distances to the circle, with its value on the circle. -/
def ratio (S : ℂ → ℂ) (y : ℂ) : ℝ :=
  if ‖y‖ = 1 then -(fderiv ℝ (fun w => 1 - ‖S w‖ ^ 2) y y) / 2 else (1 - ‖S y‖ ^ 2) / (1 - ‖y‖ ^ 2)

theorem one_sub_ne {y : ℂ} (h : ‖y‖ ≠ 1) : 1 - ‖y‖ ^ 2 ≠ 0 := by
  intro h1
  have h2 : (1 - ‖y‖) * (1 + ‖y‖) = 0 := by linarith
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact h (by linarith)
  · linarith [norm_nonneg y]

theorem ratio_cont {S : ℂ → ℂ} {N : Set ℂ} (hN : IsOpen N) (hS : DifferentiableOn ℂ S N)
    (h1 : ∀ y ∈ N, ‖y‖ = 1 → ‖S y‖ = 1) : ContinuousOn (ratio S) N := by
  set ρ : ℂ → ℝ := fun w => 1 - ‖S w‖ ^ 2 with hρ
  have hC (y : ℂ) (hy : y ∈ N) : ContDiffAt ℝ 1 ρ y := by
    have h2 : ContDiffAt ℂ 1 S y := (hS.contDiffOn hN).contDiffAt (hN.mem_nhds hy)
    exact contDiffAt_const.sub ((h2.restrict_scalars ℝ).norm_sq ℝ)
  intro y hy
  refine ContinuousAt.continuousWithinAt ?_
  by_cases hn : ‖y‖ = 1
  · have hD := (hC y hy).fderiv_right (m := 0) (by norm_num)
    have hA : ContinuousWithinAt (ratio S) {w : ℂ | ‖w‖ = 1} y := by
      have h2 : ContinuousAt (fun w => -(fderiv ℝ ρ w w) / 2) y :=
        ((hD.continuousAt.clm_apply continuousAt_id).neg).div_const _
      exact h2.continuousWithinAt.congr (fun w hw => ite_eq_left hw) (ite_eq_left hn)
    have hB : ContinuousWithinAt (ratio S) {w : ℂ | ‖w‖ = 1}ᶜ y := by
      have hy0 : y ≠ 0 := norm_ne_zero_iff.1 (by rw [hn]; exact one_ne_zero)
      let p : ℂ → ℂ := fun w => (‖w‖⁻¹ : ℝ) • w
      have hp : ContinuousAt p y :=
        (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.2 hy0)).smul continuousAt_id
      have hpy : p y = y := by show (‖y‖⁻¹ : ℝ) • y = y; rw [hn, inv_one, one_smul]
      set ℓ := fderiv ℝ ρ y with hℓ
      have hst : HasStrictFDerivAt ρ ℓ y := (hC y hy).hasStrictFDerivAt one_ne_zero
      have ht : Tendsto (fun w => (w, p w)) (𝓝 y) (𝓝 (y, y)) := by
        have h3 : ContinuousAt (fun w => (w, p w)) y := continuousAt_id.prodMk hp
        have h4 := h3.tendsto
        simp only [hpy] at h4
        exact h4
      have hlin : ContinuousAt (fun w => -(ℓ (p w)) / (1 + ‖w‖)) y :=
        ((ℓ.continuous.continuousAt.comp hp).neg).div (continuous_const.add continuous_norm).continuousAt
          (by positivity)
      have hval : -(ℓ (p y)) / (1 + ‖y‖) = ratio S y := by
        unfold ratio; rw [ite_eq_left hn, hpy, hn]; norm_num; rfl
      show Tendsto (ratio S) (𝓝[{w : ℂ | ‖w‖ = 1}ᶜ] y) (𝓝 (ratio S y))
      rw [← hval, Metric.tendsto_nhds]
      intro ε hε
      have e1 := (hst.isLittleO.comp_tendsto ht).def (half_pos hε)
      have e2 := Metric.tendsto_nhds.1 hlin.tendsto (ε / 2) (half_pos hε)
      have e3 : ∀ᶠ w in 𝓝 y, p w ∈ N := hp.eventually (by rw [hpy]; exact hN.mem_nhds hy)
      have e4 : ∀ᶠ w in 𝓝 y, w ≠ 0 := isOpen_ne.mem_nhds hy0
      filter_upwards [nhdsWithin_le_nhds e1, nhdsWithin_le_nhds e2, nhdsWithin_le_nhds e3,
        nhdsWithin_le_nhds e4, self_mem_nhdsWithin] with w a1 a2 a3 a4 a5
      have hw0 : 0 < ‖w‖ := norm_pos_iff.2 a4
      have hpn : ‖p w‖ = 1 := by
        show ‖(‖w‖⁻¹ : ℝ) • w‖ = 1
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw0.ne']
      have hρp : ρ (p w) = 0 := by show 1 - ‖S (p w)‖ ^ 2 = 0; rw [h1 _ a3 hpn]; norm_num
      have hdiff : w - p w = (‖w‖ - 1) • p w := by
        show w - (‖w‖⁻¹ : ℝ) • w = (‖w‖ - 1) • ((‖w‖⁻¹ : ℝ) • w)
        rw [smul_smul, sub_mul, mul_inv_cancel₀ hw0.ne', one_mul, sub_smul, one_smul]
      have h5 : ‖w - p w‖ = |‖w‖ - 1| := by rw [hdiff, norm_smul, hpn, mul_one, Real.norm_eq_abs]
      have a1' : |ρ w - (‖w‖ - 1) * ℓ (p w)| ≤ ε / 2 * |‖w‖ - 1| := by
        have h6 : ‖ρ w - ρ (p w) - ℓ (w - p w)‖ ≤ ε / 2 * ‖w - p w‖ := a1
        rwa [hρp, sub_zero, h5, hdiff, ℓ.map_smul, smul_eq_mul, Real.norm_eq_abs] at h6
      have hne := one_sub_ne a5
      have hr : ratio S w = ρ w / (1 - ‖w‖ ^ 2) := ite_eq_right a5
      have h7 : |ratio S w - -(ℓ (p w)) / (1 + ‖w‖)| ≤ ε / 2 := by
        have h8 : ratio S w - -(ℓ (p w)) / (1 + ‖w‖) =
            (ρ w - (‖w‖ - 1) * ℓ (p w)) / (1 - ‖w‖ ^ 2) := by
          have h9 : 1 + ‖w‖ ≠ 0 := by positivity
          rw [hr, eq_div_iff hne, sub_mul, div_mul_cancel₀ _ hne, div_mul_eq_mul_div,
            sub_right_inj, div_eq_iff h9]
          ring
        rw [h8, abs_div, div_le_iff₀ (abs_pos.2 hne)]
        refine a1'.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        have h10 : 1 - ‖w‖ ^ 2 = -((‖w‖ - 1) * (1 + ‖w‖)) := by ring
        rw [h10, abs_neg, abs_mul, abs_of_pos (show 0 < 1 + ‖w‖ by positivity)]
        nlinarith [abs_nonneg (‖w‖ - 1)]
      rw [Real.dist_eq] at a2 ⊢
      calc |ratio S w - -(ℓ (p y)) / (1 + ‖y‖)| ≤ |ratio S w - -(ℓ (p w)) / (1 + ‖w‖)| +
            |-(ℓ (p w)) / (1 + ‖w‖) - -(ℓ (p y)) / (1 + ‖y‖)| := abs_sub_le _ _ _
        _ < ε := by linarith
    have := hA.union hB
    rwa [union_compl_self, continuousWithinAt_univ] at this
  · have h2 : ContinuousAt (fun w => ρ w / (1 - ‖w‖ ^ 2)) y :=
      (hC y hy).continuousAt.div (by fun_prop) (one_sub_ne hn)
    refine h2.congr ?_
    filter_upwards [(isOpen_ne_fun continuous_norm continuous_const).mem_nhds hn] with w hw
    exact (ite_eq_right hw).symm

/-- A neighbourhood of the circle contains a closed collar. -/
theorem annulus_in {O : Set ℂ} (hO : IsOpen O) (hs : sphere (0 : ℂ) 1 ⊆ O) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ y : ℂ, |‖y‖ - 1| ≤ η → y ∈ O := by
  obtain ⟨δ, hδ, h⟩ := (isCompact_sphere (0 : ℂ) 1).exists_cthickening_subset_open hO hs
  refine ⟨min δ (1 / 2), lt_min hδ (by norm_num), (min_le_right _ _).trans_lt (by norm_num),
    fun y hy => h ?_⟩
  have h1 := hy.trans (min_le_right _ _)
  have hy0 : 0 < ‖y‖ := by have := (abs_le.1 h1).1; linarith
  refine mem_cthickening_of_dist_le y ((‖y‖⁻¹ : ℝ) • y) δ _ ?_ ?_
  · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hy0.ne']
  · have h2 : y - (‖y‖⁻¹ : ℝ) • y = (1 - ‖y‖⁻¹) • y := by rw [sub_smul, one_smul]
    rw [dist_eq_norm, h2, norm_smul, Real.norm_eq_abs, ← abs_of_pos hy0, ← abs_mul, abs_of_pos hy0,
      sub_mul, inv_mul_cancel₀ hy0.ne', one_mul]
    exact hy.trans (min_le_left _ _)

/-- A conformal map which respects the circle and its two sides, near the circle. -/
structure Across (T : ℂ → ℂ) (O : Set ℂ) : Prop where
  isOpen : IsOpen O
  circle : sphere (0 : ℂ) 1 ⊆ O
  diff : DifferentiableOn ℂ T O
  inj : InjOn T O
  sides : ∀ z ∈ O, (‖z‖ < 1 → ‖T z‖ < 1) ∧ (‖z‖ = 1 → ‖T z‖ = 1) ∧ (1 < ‖z‖ → 1 < ‖T z‖)
  surj : sphere (0 : ℂ) 1 ⊆ T '' sphere 0 1

section
variable {T : ℂ → ℂ} {O : Set ℂ} (h : Across T O)
include h

theorem Across.left {z : ℂ} (hz : z ∈ O) : Function.invFunOn T O (T z) = z :=
  h.inj.leftInvOn_invFunOn hz

theorem Across.symm : Across (Function.invFunOn T O) (T '' O) := by
  have hl := fun z hz => h.left (z := z) hz
  refine ⟨SmallGammaGeodesics.CC.isOpen_image_conf h.isOpen h.diff h.inj,
    h.surj.trans (image_mono h.circle),
    SmallGammaGeodesics.CC.differentiableOn_leftInv h.isOpen h.diff h.inj hl, ?_, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ he
    rw [hl z hz, hl w hw] at he; rw [he]
  · rintro _ ⟨z, hz, rfl⟩
    rw [hl z hz]
    obtain ⟨a, b, c⟩ := h.sides z hz
    refine ⟨fun k => ?_, fun k => ?_, fun k => ?_⟩
    · rcases lt_trichotomy ‖z‖ 1 with j | j | j
      · exact j
      · linarith [b j]
      · linarith [c j]
    · rcases lt_trichotomy ‖z‖ 1 with j | j | j
      · linarith [a j]
      · exact j
      · linarith [c j]
    · rcases lt_trichotomy ‖z‖ 1 with j | j | j
      · linarith [a j]
      · linarith [b j]
      · exact j
  · intro z hz
    refine ⟨T z, ?_, hl z (h.circle hz)⟩
    exact mem_sphere_zero_iff_norm.2 ((h.sides z (h.circle hz)).2.1 (mem_sphere_zero_iff_norm.1 hz))

/-- The ratio is positive. -/
theorem Across.ratio_pos {z : ℂ} (hz : z ∈ O) : 0 < ratio T z := by
  have hS := h.symm
  set S := Function.invFunOn T O with hSd
  have hoff : ∀ {T : ℂ → ℂ} {O : Set ℂ}, Across T O → ∀ z ∈ O, ‖z‖ ≠ 1 → 0 < ratio T z := by
    intro T O h z hz hn
    obtain ⟨a, -, c⟩ := h.sides z hz
    unfold ratio
    rw [ite_eq_right hn]
    rcases lt_or_gt_of_ne hn with j | j
    · have := a j
      exact div_pos (by nlinarith [norm_nonneg (T z)]) (by nlinarith [norm_nonneg z])
    · have := c j
      exact div_pos_of_neg_of_neg (by nlinarith) (by nlinarith)
  by_cases hn : ‖z‖ = 1
  · have hc1 := ratio_cont h.isOpen h.diff (fun y hy => (h.sides y hy).2.1)
    have hc2 := ratio_cont hS.isOpen hS.diff (fun y hy => (hS.sides y hy).2.1)
    have hF : ContinuousOn (fun y => ratio T y * ratio S (T y)) O :=
      hc1.mul (hc2.comp h.diff.continuousOn (mapsTo_image T O))
    have hb : (𝓝[ball (0 : ℂ) 1] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
      rw [closure_ball _ one_ne_zero]; exact mem_closedBall_zero_iff.2 hn.le)
    have hO := h.isOpen.mem_nhds hz
    have t1 : Tendsto (fun y => ratio T y * ratio S (T y)) (𝓝[ball (0 : ℂ) 1] z)
        (𝓝 (ratio T z * ratio S (T z))) :=
      (hF.continuousAt hO).tendsto.mono_left nhdsWithin_le_nhds
    have t2 : Tendsto (ratio T) (𝓝[ball (0 : ℂ) 1] z) (𝓝 (ratio T z)) :=
      (hc1.continuousAt hO).tendsto.mono_left nhdsWithin_le_nhds
    have ev : ∀ᶠ y in 𝓝[ball (0 : ℂ) 1] z, y ∈ O ∧ ‖y‖ < 1 := by
      filter_upwards [nhdsWithin_le_nhds hO, self_mem_nhdsWithin] with y h1 h2
      exact ⟨h1, mem_ball_zero_iff.1 h2⟩
    have h1 : ratio T z * ratio S (T z) = 1 := by
      refine tendsto_nhds_unique t1 (tendsto_const_nhds.congr' ?_)
      filter_upwards [ev] with y hy
      have k1 : ‖T y‖ ≠ 1 := ((h.sides y hy.1).1 hy.2).ne
      have k2 := one_sub_ne k1
      have k3 := one_sub_ne hy.2.ne
      unfold ratio
      rw [ite_eq_right hy.2.ne, ite_eq_right k1, hSd, h.left hy.1]
      field_simp
    have h2 : 0 ≤ ratio T z := ge_of_tendsto t2 (by
      filter_upwards [ev] with y hy
      exact (hoff h y hy.1 hy.2.ne).le)
    refine lt_of_le_of_ne h2 fun h3 => ?_
    rw [← h3, zero_mul] at h1
    exact zero_ne_one h1
  · exact hoff h z hz hn

end
end CriticalFK.P1195
