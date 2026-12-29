import CriticalFK.P231Point
import CriticalFK.P475Window
import MoT.S03S1A

/-! P1974: `S11.NoPointPart` does not see a conformal map f of the disk INTO the disk: `P231.noPoint_move` with f in place of an automorphism. The inverse
of f lives on the image of f only; the pushed tests have their support there. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace IGBlueprint MoT
open scoped NNReal ENNReal Classical Distributions
namespace CriticalFK.P1974
open S11 MoT.Sk03 P231

/-- `P231.exists_germ` for any window. -/
theorem exists_germ {V : Window} {q : ℂ → ℂ} (hq : DifferentiableOn ℂ q (points V)) {z₀ : ℂ}
    (hz : z₀ ∈ points V) (h0 : q z₀ ≠ 0) : ∃ κ : ℂ → ℂ, ContDiff ℝ Sm κ ∧
      (∃ r > 0, ∀ v, ‖v‖ < r → z₀ + v ∈ points V ∧ κ v = q (z₀ + v)) ∧
      ∃ c > 0, ∀ v, c ≤ ‖κ v‖ := by
  have hO : IsOpen (points V) := V.isOpen
  have hn : 0 < ‖q z₀‖ := norm_pos_iff.2 h0
  have h1 : ∀ᶠ w in 𝓝 z₀, w ∈ points V ∧ ‖q w - q z₀‖ < ‖q z₀‖ / 2 := by
    have := (hq.differentiableAt (hO.mem_nhds hz)).continuousAt
    have h2 : ∀ᶠ w in 𝓝 z₀, ‖q w - q z₀‖ < ‖q z₀‖ / 2 := by
      simpa [dist_eq_norm] using Metric.tendsto_nhds.1 this _ (half_pos hn)
    exact Filter.Eventually.and (hO.mem_nhds hz) h2
  obtain ⟨R, hR, hB⟩ := Metric.eventually_nhds_iff_ball.1 h1
  have hv : ∀ v : ℂ, ‖v‖ < R → z₀ + v ∈ Metric.ball z₀ R := fun v h => by
    simpa [dist_eq_norm] using h
  let η : ContDiffBump (0 : ℂ) := ⟨R / 4, R / 2, by positivity, by linarith⟩
  let κ : ℂ → ℂ := fun v => q z₀ + (η v : ℂ) * (q (z₀ + v) - q z₀)
  refine ⟨κ, ?_, ⟨R / 4, by positivity, fun v h => ⟨(hB _ (hv v (by linarith))).1, ?_⟩⟩,
    ‖q z₀‖ / 2, by positivity, fun v => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro v
    by_cases h : ‖v‖ < R
    · have h3 : ContDiffAt ℝ Sm q (z₀ + v) := by
        have : ContDiffOn ℂ Sm q (points V) := hq.contDiffOn hO
        exact (this.contDiffAt (hO.mem_nhds (hB _ (hv v h)).1)).restrict_scalars ℝ
      have h4 : ContDiffAt ℝ Sm (fun v : ℂ => q (z₀ + v)) v :=
        ContDiffAt.comp v h3 (contDiffAt_const.add contDiffAt_id)
      exact contDiffAt_const.add
        ((Complex.ofRealCLM.contDiff.contDiffAt.comp v η.contDiff.contDiffAt).mul
          (h4.sub contDiffAt_const))
    · have h3 : ∀ᶠ w : ℂ in 𝓝 v, κ w = q z₀ := by
        have : ∀ᶠ w : ℂ in 𝓝 v, R / 2 < ‖w‖ :=
          continuous_norm.continuousAt.eventually (lt_mem_nhds (by linarith))
        filter_upwards [this] with w hw
        have : η w = 0 := η.zero_of_le_dist (by simpa [dist_eq_norm] using hw.le)
        simp [κ, this]
      exact (contDiffAt_const (c := q z₀)).congr_of_eventuallyEq h3
  · have : η v = 1 := η.one_of_mem_closedBall (by simpa [dist_eq_norm] using h.le)
    simp [κ, this]
  · have h3 : ‖(η v : ℂ) * (q (z₀ + v) - q z₀)‖ ≤ ‖q z₀‖ / 2 := by
      by_cases h : ‖v‖ < R
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg η.nonneg]
        calc _ ≤ 1 * ‖q (z₀ + v) - q z₀‖ := mul_le_mul_of_nonneg_right η.le_one (norm_nonneg _)
          _ ≤ _ := by rw [one_mul]; exact (hB _ (hv v h)).2.le
      · have : η v = 0 := η.zero_of_le_dist (by
          have : R / 2 ≤ ‖v‖ := by linarith
          simpa [dist_eq_norm] using this)
        rw [this, Complex.ofReal_zero, zero_mul, norm_zero]; positivity
    have h4 := norm_sub_le_norm_add (q z₀) ((η v : ℂ) * (q (z₀ + v) - q z₀))
    show _ ≤ ‖q z₀ + _‖
    linarith

/-- A conformal map with its image and its inverse there. -/
theorem exists_inverse {f : ℂ → ℂ} (hf : Conf f dWin dWin) : ∃ (V : Window) (g : ℂ → ℂ), points V = f '' points dWin ∧ V ≤ dWin ∧ Conf g V dWin ∧
    (∀ z ∈ points dWin, g (f z) = z) ∧ ∀ w ∈ points V, f (g w) = w := by
  have hp := P475.wimg_pts hf
  have ho : ConfOnto f dWin (P475.wimg f) := ⟨hf.diff, by rw [hp]; exact hf.inj.bijOn_image⟩
  have hi := MoT.S03S1.confOnto_inv ho
  exact ⟨P475.wimg f, _, hp, P475.wimg_le hf, hi.conf, fun z hz => hf.inj.leftInvOn_invFunOn hz, fun w hw => ho.2.surjOn.rightInvOn_invFunOn hw⟩

/-- The quotient of the inverse. -/
theorem exists_factor {V : Window} {g : ℂ → ℂ} (hg : Conf g V dWin) {z₀ : ℂ} (h0 : z₀ ∈ points V) :
    ∃ q : ℂ → ℂ, DifferentiableOn ℂ q (points V) ∧ q z₀ ≠ 0 ∧ ∀ w, (w - z₀) * q w = g w - g z₀ := by
  refine ⟨dslope g z₀, (Complex.differentiableOn_dslope (V.isOpen.mem_nhds h0)).2 hg.diff, ?_, fun w => ?_⟩
  · rw [dslope_same]; exact hg.deriv_ne h0
  · exact sub_smul_dslope g z₀ w

theorem tendsto_push {V : Window} {f g : ℂ → ℂ} (hf : Conf f dWin dWin) (hg : Conf g V dWin) (hV : V ≤ dWin) (hr : ∀ w ∈ points V, f (g w) = w)
    {k : Fld dWin} {z₁ : ℂ} (hz : z₁ ∈ points dWin) (h0 : f z₁ ∈ points V) (hl : g (f z₁) = z₁)
    (h : NoPointPart k (f z₁)) (ψ : Test dWin) (hψ : tsupport ψ ⊆ points V) {χ : ℂ → ℝ} (hχ : smooth χ)
    (hc : HasCompactSupport χ) {Θ : ℝ → Test dWin} (hΘ : ∀ ε, ∀ w, Θ ε w = χ ((ε⁻¹ : ℝ) • (g w - z₁)) * ψ w) :
    Tendsto (fun ε => k (Θ ε)) (𝓝[>] 0) (𝓝 0) := by
  set z₀ := f z₁ with hz₀
  obtain ⟨q, hq, hq0, hqe⟩ := exists_factor hg h0
  rw [hl] at hqe
  obtain ⟨κ, hκ, ⟨r, hr0, hκr⟩, c, hcp, hκc⟩ := exists_germ hq h0 hq0
  obtain ⟨R, hRp, hR⟩ : ∃ R > 0, ∀ u, R ≤ ‖u‖ → χ u = 0 := by
    obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_ball 0
    refine ⟨max R 1, by positivity, fun u hu => image_eq_zero_of_notMem_tsupport fun ht => ?_⟩
    have := mem_ball_zero_iff.1 (hR ht)
    exact absurd ((le_max_left R 1).trans hu) (not_le.2 this)
  let F : ℝ → ℂ → ℝ := fun ε u => χ (u * κ ((ε : ℂ) * u)) * ψ (z₀ + (ε : ℂ) * u)
  have hF : ContDiff ℝ Sm (Function.uncurry F) := by
    have a1 : ContDiff ℝ Sm fun p : ℝ × ℂ => (p.1 : ℂ) * p.2 :=
      (Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_snd
    exact (ContDiff.comp hχ (contDiff_snd.mul (hκ.comp a1))).mul
      (ψ.contDiff.comp (contDiff_const.add a1))
  let K : Compacts ℂ := ⟨Metric.closedBall 0 (R / c), isCompact_closedBall _ _⟩
  have hs : ∀ x : ℝ, ContDiff ℝ Sm (F x) := fun x => hF.comp (contDiff_const.prodMk contDiff_id)
  have hK : ∀ x : ℝ, ∀ y ∉ (K : Set ℂ), F x y = 0 := by
    intro x y hy
    have hy : R / c < ‖y‖ := by simpa [K] using hy
    show χ _ * _ = 0
    rw [hR, zero_mul]
    rw [norm_mul]
    calc R = R / c * c := by field_simp
      _ ≤ _ := mul_le_mul hy.le (hκc _) hcp.le (norm_nonneg _)
  have hG := LQGMetric.continuous_testFamK K F hs hK fun i =>
    P40.Scale.continuous_iteratedFDeriv_snd_gen hF i
  have hKU : (K : Set ℂ) ⊆ points (bigBall (R / c + 1)) := fun u hu => by
    have hu : ‖u‖ ≤ R / c := by simpa [K] using hu
    simpa [points, bigBall] using lt_of_le_of_lt hu (lt_add_one _)
  obtain ⟨δ, hδ, hδr⟩ : ∃ δ > 0, ∀ z, ‖z - z₁‖ < δ → ‖f z - z₀‖ < r := by
    have h1 := (hf.diff.differentiableAt (dWin.isOpen.mem_nhds hz)).continuousAt
    obtain ⟨δ, hδ, h2⟩ := Metric.continuousAt_iff.1 h1 r hr0
    exact ⟨δ, hδ, fun z h3 => by simpa [dist_eq_norm] using h2 (by simpa [dist_eq_norm] using h3)⟩
  have hfam : ∀ ε : ℝ, 0 < ε → ε * R < r * c → ε * R < δ → ∀ w,
      Θ ε w = F ε ((ε : ℂ)⁻¹ * (w - z₀)) := by
    intro ε hε h1 h2 w
    have hε' : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε.ne'
    have e : (ε : ℂ) * ((ε : ℂ)⁻¹ * (w - z₀)) = w - z₀ := by field_simp
    rw [hΘ]
    show _ = χ (_ * κ ((ε : ℂ) * _)) * ψ (z₀ + (ε : ℂ) * _)
    rw [e, add_sub_cancel]
    by_cases hw : w ∈ points V
    swap
    · rw [image_eq_zero_of_notMem_tsupport fun ht => hw (hψ ht), mul_zero, mul_zero]
    congr 1
    by_cases hd : ‖w - z₀‖ < r
    · have := (hκr _ hd).2
      rw [add_sub_cancel] at this
      rw [this, mul_assoc, hqe, Complex.real_smul, Complex.ofReal_inv]
    · rw [not_lt] at hd
      rw [hR, hR]
      · rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε, mul_assoc,
          le_inv_mul_iff₀ hε]
        exact h1.le.trans (mul_le_mul hd (hκc _) hcp.le (norm_nonneg _))
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hε), le_inv_mul_iff₀ hε]
        refine h2.le.trans (not_lt.1 fun h3 => ?_)
        have := hδr _ h3
        rw [hr w hw] at this
        exact absurd this (not_lt.2 hd)
  refine tendsto_of_seq_tendsto fun ε hε => ?_
  have hz0 : z₀ ∈ points dWin := hV h0
  have h1 := P99.tendsto_pair hKU (conv_zoom hz0 h (R / c + 1) hε)
    ((hG.tendsto 0).comp (tendsto_nhdsWithin_iff.1 hε).1)
  refine Tendsto.congr' ?_ h1
  have small : ∀ a b : ℝ, 0 < b → ∀ᶠ e : ℝ in 𝓝[>] 0, e * a < b := fun a b hb => by
    have : Tendsto (fun ε : ℝ => ε * a) (𝓝[>] 0) (𝓝 (0 * a)) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).mul_const _
    rw [zero_mul] at this
    exact this.eventually (gt_mem_nhds hb)
  filter_upwards [hε.eventually (small_maps hz0 (R / c + 1)), hε.eventually (small R _ (mul_pos hr0 hcp)),
    hε.eventually (small R _ hδ), hε.eventually self_mem_nhdsWithin] with n h4 h5 h6 (h7 : 0 < ε n)
  exact zoom_apply k h7 h4 _ (Θ (ε n)) (hfam _ h7 h5 h6)

/-- The additive part vanishes in the limit (as in `P231.noPoint_move`). -/
theorem tendsto_extra {a : ℂ → ℝ} (ha : ContinuousOn a (points dWin)) (φ : Test dWin) (z₁ : ℂ) {χ : ℂ → ℝ} (hχ : smooth χ)
    (hc : HasCompactSupport χ) {θ : ℝ → Test dWin} (hθ : ∀ ε z, θ ε z = χ ((ε⁻¹ : ℝ) • (z - z₁)) * φ z) :
    Tendsto (fun ε : ℝ => ∫ z, a z * θ ε z) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨M, hM⟩ := hχ.continuous.bounded_above_of_compact_support hc
  have h2 : Tendsto (fun ε : ℝ => ∫ z, a z * θ ε z) (𝓝[>] 0) (𝓝 (∫ _ : ℂ, (0 : ℝ))) := by
    have hi : Integrable fun z => a z * φ z :=
      Lib.N21_2Fin.integrable_mul_test ha φ
    refine tendsto_integral_filter_of_dominated_convergence (fun z => M * ‖a z * φ z‖) ?_ ?_
      (hi.norm.const_mul M) ?_
    · refine Eventually.of_forall fun ε => ?_
      exact (Lib.N21_2Fin.integrable_mul_test ha (θ ε)).aestronglyMeasurable
    · refine Eventually.of_forall fun ε => ae_of_all _ fun z => ?_
      rw [hθ, mul_left_comm, norm_mul]
      exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)
    · have h3 : ∀ᵐ z : ℂ, z ≠ z₁ := by
        refine measure_eq_zero_iff_ae_notMem.1 (measure_singleton z₁)
      filter_upwards [h3] with z hz3
      obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_ball 0
      have hp : 0 < ‖z - z₁‖ := norm_pos_iff.2 (sub_ne_zero.2 hz3)
      have h4 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε * R < ‖z - z₁‖ := by
        have : Tendsto (fun ε : ℝ => ε * R) (𝓝[>] 0) (𝓝 (0 * R)) :=
          (tendsto_id.mono_left nhdsWithin_le_nhds).mul_const _
        rw [zero_mul] at this
        exact this.eventually (gt_mem_nhds hp)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [h4, self_mem_nhdsWithin] with ε h5 (h6 : 0 < ε)
      have h8 : χ ((ε⁻¹ : ℝ) • (z - z₁)) = 0 := by
        refine image_eq_zero_of_notMem_tsupport fun ht => ?_
        have h7 := mem_ball_zero_iff.1 (hR ht)
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 h6), inv_mul_lt_iff₀ h6] at h7
        exact lt_asymm h5 h7
      rw [hθ, h8, zero_mul, mul_zero]
  rwa [integral_zero] at h2

/-- **No part at a point, in a chart of a part of the disk.** -/
theorem noPoint_conf {f : ℂ → ℂ} (hf : Conf f dWin dWin) {k : Fld dWin} {z₁ : ℂ} (hz : z₁ ∈ points dWin)
    (h : NoPointPart k (f z₁)) {a : ℂ → ℝ} (ha : ContinuousOn a (points dWin)) : NoPointPart (pullAdd dWin f a k) z₁ := by
  intro φ χ hχ hc
  obtain ⟨V, g, hVi, hVd, hg, hl, hr⟩ := exists_inverse hf
  have hfV : ∀ z ∈ points dWin, f z ∈ points V := fun z hz => hVi ▸ mem_image_of_mem f hz
  choose θ hθ using fun ε : ℝ => exists_cut φ hχ z₁ ε
  obtain ⟨ψ, hψ, hψs⟩ := Lib.N21_2Fin.exists_push hf.diff hf.inj hf.maps φ
  choose Θ hΘ hΘs using fun ε => Lib.N21_2Fin.exists_push hf.diff hf.inj hf.maps (θ ε)
  have hs : tsupport ψ ⊆ points V := hψs.trans (hVi ▸ image_mono φ.tsupport_subset)
  have hv : ∀ ε w, Θ ε w = χ ((ε⁻¹ : ℝ) • (g w - z₁)) * ψ w := by
    intro ε w
    by_cases hw : w ∈ points V
    · obtain ⟨z, hz', rfl⟩ : w ∈ f '' points dWin := hVi ▸ hw
      have hd : ‖deriv f z‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 (hf.deriv_ne hz'))
      refine mul_right_cancel₀ hd ?_
      rw [(hΘ ε).val z hz', hθ, mul_assoc, hψ.val z hz', hl z hz']
    · rw [(hΘ ε).off w (hVi ▸ hw), image_eq_zero_of_notMem_tsupport fun ht => hw (hs ht), mul_zero]
  have h3 := (tendsto_push hf hg hVd hr hz (hfV _ hz) (hl _ hz) h ψ hs hχ hc hv).add (tendsto_extra ha φ z₁ hχ hc hθ)
  rw [add_zero] at h3
  refine h3.congr fun ε => ?_
  rw [asTest_of (θ ε) (hθ ε)]
  exact ((hΘ ε).apply hf.diff hf.inj hf.maps ha k).symm

end CriticalFK.P1974
