import CriticalFK.P1194Series
import CriticalFK.P1194Mobius
import CriticalFK.P1085Extension
import CriticalFK.P205Level
import SupercriticalConformalCovariance.Reversal.Inverse

/-! P1194: on the event of the disc field, read through ONE conformal map onto the
region, the trace is constant in ALL extended charts of the region. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Topology Metric IGBlueprint
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal
open scoped Real ContDiff Classical
namespace CriticalFK.P1194
open S10 P205 IGBlueprint.Lib.N36_3
open SupercriticalConformalCovariance.Reversal (inverse_conformal confPushTest_inverse_right
  confPushTest_inverse_eq_confPullFun)

theorem flat_window (W : Window) : flat (onSphere W) = points W :=
  preimage_image_eq _ OnePoint.coe_injective

/-- The transition of two charts is a disc automorphism. -/
theorem transition {W : Window} {φ : ℂ → ℂ}
    (hφ : IsConformalBijection φ (points dWin) (points W)) {f : SphereMap}
    (hf : Extended f disc (onSphere W)) :
    ∃ l a : ℂ, ‖l‖ = 1 ∧ ‖a‖ < 1 ∧ ∀ z ∈ D, coord f (φ z) = l * diskMob a z := by
  have hd : DifferentiableOn ℂ (coord f) (points W) := by
    rw [← flat_window]; exact coord_diff hf
  have hi : InjOn (coord f) (points W) := by rw [← flat_window]; exact coord_inj hf
  have him : coord f '' points W = D := by
    rw [← flat_window, coord_image hf]
    ext w
    refine ⟨fun h => mem_ball_zero_iff.2 h.1, fun h => ⟨mem_ball_zero_iff.1 h, fun hp => ?_⟩⟩
    obtain ⟨z, -, hz⟩ := hp ▸ disc_in hf (mem_ball_zero_iff.1 h)
    exact OnePoint.coe_ne_infty z hz
  rw [P205.points_dWin] at hφ
  have hb : BijOn (coord f) (points W) D := ⟨fun z hz => him ▸ mem_image_of_mem _ hz, hi, him.ge⟩
  have hN := hb.comp hφ.2
  obtain ⟨a, ha, h0⟩ := hN.surjOn (show (0 : ℂ) ∈ D from mem_ball_self one_pos)
  obtain ⟨l, hl, h⟩ := disk_automorphism (hd.comp hφ.1 hφ.2.mapsTo) hN ha h0
  exact ⟨l, a, hl, mem_ball_zero_iff.1 ha, h⟩

theorem full_trace {U W : Window} (hWU : W ≤ U) (h : Fld U) {φ : ℂ → ℂ}
    (hφ : IsConformalBijection φ (points dWin) (points W)) {c : ℝ}
    (hg : Event c (distPullback hφ (restrictField W h))) {f : SphereMap}
    (hf : Extended f disc (onSphere W)) : AngularTrace h f c := by
  intro θ ψ hψ
  obtain ⟨l, a, hl, ha, htr⟩ := transition hφ hf
  have hl' : ‖cis (-θ) * l‖ = 1 := by rw [norm_cis_mul, hl]
  obtain ⟨L, H, h1, h2, h3, h4, h5⟩ := exists_profile hl' ha hψ
  have hd : DifferentiableOn ℂ (coord f) (points W) := by
    rw [← flat_window]; exact coord_diff hf
  have hφD : IsConformalBijection φ D (points W) := by rw [← P205.points_dWin]; exact hφ
  let S : ℕ → Test W := fun n => asTest W ⇑(transportedSleeve ⊤ f θ n ψ)
  let Φ : ℕ → Test dWin := fun n => confPushTest (inverse_conformal hφ) (S n)
  have hS : ∀ᶠ n in atTop, ⇑(S n) = ⇑(transportedSleeve ⊤ f θ n ψ) := by
    filter_upwards [transported hf θ hψ] with n hn
    exact Lib.N2_3.coe_asTest _ (hn.1.trans (flat_window W).subset)
  have hprof : ∀ᶠ n in atTop, ∀ z, Φ n z = (sleeveWidth n)⁻¹ * H (pos L n z) := by
    filter_upwards [hS, P1085.transportedSleeve_formula hf θ hψ] with n hn hn' z
    have e1 : Φ n z = SmallGammaGeodesics.CC.confPullFun φ (points dWin) (S n) z :=
      congrFun (confPushTest_inverse_eq_confPullFun hφ (S n)) z
    rw [e1, P205.points_dWin]
    by_cases hz : z ∈ D
    · have hzW : φ z ∈ points W := hφD.2.mapsTo hz
      have hzn : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
      rw [SmallGammaGeodesics.CC.confPullFun_of_mem hz, hn, hn']
      have hm : pt (φ z) ∈ f '' disc := by rw [image_disc hf]; exact ⟨_, hzW, rfl⟩
      dsimp only
      rw [ite_eq_left hm, ← h5 n z hzn, htr z hz, mul_assoc (cis (-θ))]
      have hdφ : DifferentiableAt ℂ φ z := hφD.1.differentiableAt (isOpen_ball.mem_nhds hz)
      have hdc : DifferentiableAt ℂ (coord f) (φ z) := hd.differentiableAt (W.isOpen.mem_nhds hzW)
      have e2 : (fun y => cis (-θ) * l * diskMob a y) =ᶠ[𝓝 z]
          fun y => cis (-θ) * (coord f ∘ φ) y := by
        filter_upwards [isOpen_ball.mem_nhds hz] with y hy
        rw [Function.comp_apply, htr y hy, mul_assoc]
      rw [e2.deriv_eq, deriv_const_mul _ (hdc.comp z hdφ), deriv_comp z hdc hdφ, norm_cis_mul,
        norm_mul]
      ring
    · rw [SmallGammaGeodesics.CC.confPullFun_of_notMem hz]
      have h0 : H (pos L n z) = 0 := by
        by_contra h0
        have h6 := h4 _ h0
        have hx0 : side L * pos L n z 0 = depth n z := mul_div_cancel₀ _ (side_pos L).ne'
        rw [hx0] at h6
        exact hz (mem_ball_zero_iff.2 (norm_of_depth (lt_of_lt_of_le (by positivity) h6.1)))
      rw [h0, mul_zero]
  have hlim := collar_limit hg h1 h2 h3 h4 hprof
  have hlim' := hlim.add_const (c * ∫ t, ψ t)
  rw [zero_add] at hlim'
  refine hlim'.congr' ?_
  filter_upwards [hS, mass_sleeve hf θ hψ, P1085.transportedSleeve_formula hf θ hψ]
    with n hn hmass hform
  have hback : confPushTest hφ (Φ n) = S n := confPushTest_inverse_right hφ (S n)
  have e1 : distPullback hφ (restrictField W h) (Φ n) = h (transportedSleeve U f θ n ψ) := by
    show restrictField W h (confPushTest hφ (Φ n)) = _
    rw [hback, Lib.N2_3R.restrictField_apply hWU, hn, hform]
    rfl
  have e2 : ∫ z, c * Φ n z = c * ∫ t, ψ t := by
    have h6 := integral_mul_confPushTest hφ (Φ n) fun _ => c
    rw [hback, hn, integral_const_mul] at h6
    rw [← h6]
    exact congrArg _ hmass
  rw [e1, e2, sub_add_cancel]

end CriticalFK.P1194
