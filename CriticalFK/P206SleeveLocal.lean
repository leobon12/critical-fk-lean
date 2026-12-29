import CriticalFK.P205Inverse
import CriticalFK.P205Side
import IGBlueprint.Lib.N27_3_FieldTransfer

/-! Boundary sleeves eventually lie in any open neighborhood of the
boundary. Thus a field which vanishes in that neighborhood contributes
zero to every sleeve trace, including charts whose interior contains the pole. -/
noncomputable section
open MeasureTheory Set Filter Topology Metric IGBlueprint
open scoped Classical
namespace CriticalFK.P206
open S10 P205 Lib

theorem boundary_collar {f : SphereMap} {V O : Region}
    (hf : Extended f disc V) (hO : IsOpen O) (hVO : frontier V ⊆ O) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ w : ℂ, ρ < ‖w‖ → ‖w‖ < 1 → f (pt w) ∈ O := by
  have hS : IsClosed (closure V ∩ Oᶜ) := isClosed_closure.inter hO.isClosed_compl
  have hSV : closure V ∩ Oᶜ ⊆ V := by
    intro z hz
    by_contra hzV
    exact hz.2 (hVO (by rw [hf.1.2.1.1.frontier_eq]; exact ⟨hz.1, hzV⟩))
  obtain ⟨ρ, h0, h1, h2⟩ := exists_avoid hf hS hSV
  refine ⟨ρ, h0, h1, fun w hw hw' => ?_⟩
  by_contra h
  exact h2 w hw hw' ⟨subset_closure (disc_in hf hw'), h⟩

/-- The support statement retains the thin annulus before applying the
chart; the weaker support-in-domain statement is insufficient for locality. -/
theorem transported_support_collar {f : SphereMap} {V : Region}
    (hf : Extended f disc V) (θ : ℝ) {ψ : ℝ → ℝ} (hψ : AngularTest ψ)
    {ρ : ℝ} (hρ : ρ < 1) :
    ∀ᶠ n in atTop, ∀ z ∈ tsupport (transportedSleeve ⊤ f θ n ψ),
      pt z ∈ V ∧ ρ < ‖coord f z‖ := by
  obtain ⟨r, -, hr, hfin⟩ := exists_collar hf
  have hev : ∀ᶠ n in atTop, 2 * sleeveWidth n < 1 - max r ρ := by
    have ht := width_tendsto.const_mul 2
    rw [mul_zero] at ht
    exact ht.eventually_lt_const (sub_pos.mpr (max_lt hr hρ))
  filter_upwards [hev] with n hn
  let W : Window := ⟨flat V, flat_open hf.1.2.1.1⟩
  have hd : DifferentiableOn ℂ (coord f) (points W) := coord_diff hf
  have hi : InjOn (coord f) (points W) := coord_inj hf
  let χ : ℂ → ℝ := fun w => sleeveDensity n ψ (cis (-θ) * w)
  have hχ : ContDiff ℝ (⊤ : ℕ∞) χ :=
    (density_smooth n hψ).comp (contDiff_const.mul contDiff_id)
  have h0 : ∀ w ∉ sleeve n, χ w = 0 := fun w hw => density_off fun h => hw (by
    simpa only [sleeve, mem_ofPred_eq, norm_cis_mul] using h)
  have hS : sleeve n ⊆ coord f '' points W := by
    show _ ⊆ coord f '' flat V
    rw [coord_image hf]
    intro w hw
    have h1 : ‖w‖ < 1 := by linarith [hw.2, width_pos n]
    exact ⟨h1, hfin w (by linarith [hw.1, le_max_left r ρ]) h1⟩
  have hform : (fun z => if pt z ∈ f '' disc then
      sleeveDensity n ψ (cis (-θ) * coord f z) * ‖deriv (coord f) z‖ ^ 2 else 0) =
      N79_1Cmn.pull W (coord f) χ := by
    funext z
    rw [image_disc hf]
    unfold N79_1Cmn.pull
    by_cases hz : pt z ∈ V
    · rw [indicator_of_mem (show z ∈ points W from hz), ite_eq_left hz]
    · rw [indicator_of_notMem (show z ∉ points W from hz), ite_eq_right hz]
  obtain ⟨h1, h2, h3⟩ := N79_1Cmn.pull_test hd hi hχ (sleeve_compact n) h0 hS
  have h4 : ⇑(transportedSleeve ⊤ f θ n ψ) = N79_1Cmn.pull W (coord f) χ := by
    funext z
    rw [← hform] at h1 h2 ⊢
    exact N4_7Inv.asTest_apply_of (V := ⊤) _ h1 h2 (fun x _ => mem_univ x) z
  intro z hz
  rw [h4] at hz
  obtain ⟨w, hw, rfl⟩ := h3 hz
  refine ⟨N79_1Cmn.back_mem (hS hw), ?_⟩
  rw [N79_1Cmn.chart_back (hS hw)]
  linarith [hw.1, le_max_right r ρ]

theorem transported_support_neighborhood {f : SphereMap} {V : Region}
    (hf : Extended f disc V) (O : Window)
    (hVO : frontier V ⊆ onSphere O) (θ : ℝ)
    {ψ : ℝ → ℝ} (hψ : AngularTest ψ) :
    ∀ᶠ n in atTop, tsupport (transportedSleeve ⊤ f θ n ψ) ⊆ points O := by
  have hO : IsOpen (onSphere O) :=
    OnePoint.isOpenEmbedding_coe.isOpenMap _ O.isOpen
  obtain ⟨ρ, -, hρ, hcol⟩ := boundary_collar hf hO hVO
  filter_upwards [transported_support_collar hf θ hψ hρ] with n hn z hz
  obtain ⟨hV, hnorm⟩ := hn z hz
  have h := hcol (coord f z) hnorm (coord_spec hf hV).1
  rw [(coord_spec hf hV).2] at h
  exact OnePoint.coe_injective.mem_set_image.1 h

theorem field_apply_zero_of_restrict {O : Window} {N : PlaneField}
    (hN : restrictField O N = 0) {φ : PlaneTest} (hφ : tsupport φ ⊆ points O) :
    N φ = 0 := by
  let ψ : Test O := ⟨φ, φ.contDiff, φ.hasCompactSupport, hφ⟩
  have he := congrArg (fun T : Fld O => T ψ) hN
  rw [N2_3R.restrictField_apply le_top] at he
  have hψ : asTest ⊤ ψ = φ := by
    ext z
    exact N4_7Inv.asTest_apply_of _ φ.contDiff φ.hasCompactSupport (fun _ _ => mem_univ _) z
  rw [hψ] at he
  exact he

theorem sleeve_zero_of_restrict {f : SphereMap} {V : Region}
    (hf : Extended f disc V) {O : Window} (hVO : frontier V ⊆ onSphere O)
    {N : PlaneField} (hN : restrictField O N = 0) (θ : ℝ)
    {ψ : ℝ → ℝ} (hψ : AngularTest ψ) :
    ∀ᶠ n in atTop, N (transportedSleeve ⊤ f θ n ψ) = 0 := by
  filter_upwards [transported_support_neighborhood hf O hVO θ hψ] with n hn
  exact field_apply_zero_of_restrict hN hn

theorem angularTrace_sub_of_restrict {f : SphereMap} {V : Region}
    (hf : Extended f disc V) {O : Window} (hVO : frontier V ⊆ onSphere O)
    {N h : PlaneField} (hN : restrictField O N = 0) {c : ℝ}
    (hh : AngularTrace h f c) : AngularTrace (h - N) f c := by
  intro θ ψ hψ
  apply (hh θ ψ hψ).congr'
  filter_upwards [sleeve_zero_of_restrict hf hVO hN θ hψ] with n hn
  change h _ = h _ - N _
  rw [hn, sub_zero]

end CriticalFK.P206
