import CriticalFK.P1167Defs
import CriticalFK.P205Level
import CriticalFK.P1085Extension

/-! P1224: a transported sleeve of a bounded disk, read by the field pulled back to the
half-plane. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory Metric IGBlueprint
open SupercriticalConformalCovariance
open scoped ContDiff Classical
namespace CriticalFK.P1224
open S10 P205 P38 Lib.N79_1Cmn

theorem flat_onSphere (U : Window) : flat (onSphere U) = points U := by
  ext z
  constructor
  · rintro ⟨w, hw, he⟩
    rwa [← show w = z from OnePoint.coe_injective he]
  · exact fun hz => ⟨z, hz, rfl⟩

/-- The disk coordinate of a bounded disk is a conformal map onto the whole disc. -/
theorem coord_conformal {U : Window} {f : SphereMap} (hf : Extended f disc (onSphere U)) :
    DifferentiableOn ℂ (coord f) (points U) ∧ BijOn (coord f) (points U) (ball 0 1) := by
  have h1 := coord_diff hf
  have h2 := coord_inj hf
  have h3 := coord_image hf
  rw [flat_onSphere] at h1 h2 h3
  refine ⟨h1, ?_⟩
  have h4 : finDisc f = ball 0 1 := by
    ext w
    rw [mem_ball_zero_iff]
    refine ⟨fun h => h.1, fun h => ⟨h, fun hp => ?_⟩⟩
    obtain ⟨z, -, hz⟩ := disc_in hf h
    exact OnePoint.coe_ne_infty z (hz.trans hp)
  rw [← h4, ← h3]
  exact h2.bijOn_image

/-- One test on the half-plane carries the reading of the sleeve. -/
theorem read_sleeve {U : Window} {f : SphereMap} (hf : Extended f disc (onSphere U))
    {b : ℂ → ℂ} (hb : IsConformalBijection b (points hWin) (points U)) (h : PlaneField)
    (c θ : ℝ) {ψ : ℝ → ℝ} (hψ : AngularTest ψ) :
    ∀ᶠ n in atTop, ∃ χ : Test hWin,
      (∀ z ∈ points hWin, χ z = sleeveDensity n ψ (cis (-θ) * coord f (b z)) *
        ‖deriv (fun u => cis (-θ) * coord f (b u)) z‖ ^ 2) ∧
      h (transportedSleeve ⊤ f θ n ψ) = fieldHeightEquiv hWin (-c)
        (pullAdd hWin b (fun _ => 0) (restrictField U h)) χ + c * ∫ t, ψ t := by
  filter_upwards [transported hf θ hψ, mass_sleeve hf θ hψ, P1085.transportedSleeve_formula hf θ hψ]
    with n hs hm hform
  set Φ := transportedSleeve ⊤ f θ n ψ with hΦ
  have hsU : tsupport Φ ⊆ points U := by rw [← flat_onSphere]; exact hs.1
  have h0 : ∀ z ∉ tsupport Φ, Φ z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport hz
  have hSb : tsupport Φ ⊆ b '' points hWin := by rw [hb.2.image_eq]; exact hsU
  obtain ⟨p1, p2, p3⟩ := pull_test hb.1 hb.2.injOn Φ.contDiff Φ.hasCompactSupport h0 hSb
  let χ : Test hWin := asTest hWin (pull hWin b Φ)
  have hχ : ∀ z, χ z = pull hWin b Φ z :=
    Lib.N4_7Inv.asTest_apply_of _ p1 p2 (p3.trans (back_sub hSb))
  let T : Test U := asTest U Φ
  have hT : ∀ z, T z = Φ z := Lib.N4_7Inv.asTest_apply_of _ Φ.contDiff Φ.hasCompactSupport hsU
  have hTΦ : asTest ⊤ T = Φ := by
    ext z
    rw [Lib.N4_7Inv.asTest_apply_of _ T.contDiff T.hasCompactSupport (fun _ _ => mem_univ _)]
    exact hT z
  obtain ⟨P, hPs, hPe, -, hPj⟩ := Lib.N4_6FieldCompose.pullAdd_rule
    hb.1 hb.2.injOn hb.2.mapsTo (b := fun _ => (0 : ℝ)) continuousOn_const
  have hPT : P χ = T := by
    ext w
    by_cases hw : w ∈ points U
    · obtain ⟨z, hz, rfl⟩ := hb.2.surjOn hw
      have hd : ‖deriv b z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2
        (QuantumZipper.CA.deriv_ne_zero_of_injOn hWin.isOpen hb.1 hb.2.injOn hz))
      refine mul_right_cancel₀ hd ((hPj χ z hz).trans ?_)
      rw [hχ, pull, indicator_of_mem hz, hT]
    · have h1 : P χ w = 0 := image_eq_zero_of_notMem_tsupport fun h => hw (by
        obtain ⟨z, hz, he⟩ := hPs χ h
        exact he ▸ hb.2.mapsTo hz)
      have h2 : T w = 0 := image_eq_zero_of_notMem_tsupport fun h => hw (T.tsupport_subset h)
      rw [h1, h2]
  have hint : ∫ z, χ z = ∫ t, ψ t := by
    have h1 := integral_pull hb.1 hb.2.injOn (fun _ => 1) Φ
      (fun z hz => h0 z fun hz' => hz (hSb hz'))
    simp only [one_mul] at h1
    simp only [hχ]
    rw [h1]
    exact hm
  refine ⟨χ, fun z hz => ?_, ?_⟩
  · have hbz : b z ∈ points U := hb.2.mapsTo hz
    have hdb : DifferentiableAt ℂ b z := hb.1.differentiableAt (hWin.isOpen.mem_nhds hz)
    have hdc : DifferentiableAt ℂ (coord f) (b z) :=
      (coord_conformal hf).1.differentiableAt (U.isOpen.mem_nhds hbz)
    have hder : deriv (fun u => cis (-θ) * coord f (b u)) z =
        cis (-θ) * (deriv (coord f) (b z) * deriv b z) :=
      ((hdc.hasDerivAt.comp z hdb.hasDerivAt).const_mul _).deriv
    have hin : pt (b z) ∈ f '' disc := by rw [image_disc hf]; exact ⟨_, hbz, rfl⟩
    rw [hχ, pull, indicator_of_mem hz, hform, hder, norm_cis_mul, norm_mul]
    simp only [ite_eq_left hin]
    ring
  · rw [fieldHeightEquiv_apply, hint, hPe, hPT, Lib.N2_3R.restrictField_apply le_top, hTΦ]
    simp

end CriticalFK.P1224
