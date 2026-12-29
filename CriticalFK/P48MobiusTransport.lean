import CriticalFK.P48MobiusJacobian
import CriticalFK.P48SphereRegular

noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P48
open ST2 S01 P10 Lib.N2_3R

theorem sphere_eq_of_ae {g h : Sphere → ℝ} (hg : Continuous g) (hh : Continuous h)
    (he : (fun z => g (pt z)) =ᵐ[volume] fun z => h (pt z)) : g = h := by
  have hp := Measure.eq_of_ae_eq he (hg.comp OnePoint.continuous_coe) (hh.comp OnePoint.continuous_coe)
  exact OnePoint.denseRange_coe.equalizer hg hh hp

theorem mobius_test_transport (f : Sphere ≃ₜ Sphere) (a b c d : ℂ)
    (hd : a * d - b * c ≠ 0) (he : ∀ x, f x = fractional a b c d x)
    (φ : Test (mobiusWindow c d)) (ψ : PlaneTest)
    (hψ : ∀ z ∈ points (mobiusWindow c d), ψ (mobiusLocal a b c d z) *
      ‖deriv (mobiusLocal a b c d) z‖ ^ 2 = φ z) :
    testTransport f (hOneTest (dividedTest (incl (mobiusWindow c d) ⊤ φ))) =
      hOneTest (dividedTest ψ) := by
  have hf := isMobius_smoothPositiveDiffeomorphism f ⟨a, b, c, d, hd, he⟩
  let t := sphereTest (dividedTest (incl (mobiusWindow c d) ⊤ φ))
  let u := sphereTest (dividedTest ψ)
  have ht := sphereTest_smooth (dividedTest (incl (mobiusWindow c d) ⊤ φ))
  have hu := sphereTest_smooth (dividedTest ψ)
  have heq : (fun x => t (f.symm x) * roundJacobian f.symm x) = u := by
    have hcomp : (fun x => t x * roundJacobian f.symm (f x)) = fun x => u (f x) := by
      apply sphere_eq_of_ae
      · exact ht.1.mul ((roundJacobian_smooth hf.2.1).1.comp f.continuous)
      · exact hu.1.comp f.continuous
      filter_upwards [mobius_finite_domain_ae a b c d hd] with z hz
      have hfp : f (pt z) = pt (mobiusLocal a b c d z) := by
        rw [he]; simp [fractional, pt, hz, mobiusLocal]
      have hJ := roundJacobian_inverse f hf.1 hf.2.1 (pt z)
      have hD : ‖deriv (mobiusLocal a b c d) z‖ ^ 2 ≠ 0 := by
        rw [(mobiusLocal_deriv a b c d z hz).deriv]
        exact pow_ne_zero _ (norm_ne_zero_iff.mpr (div_ne_zero hd (pow_ne_zero _ hz)))
      rw [roundJacobian_mobius f a b c d hd he hz] at hJ
      change (dividedTest (incl (mobiusWindow c d) ⊤ φ)) z * _ = u (f (pt z))
      rw [hfp]
      change (dividedTest (incl (mobiusWindow c d) ⊤ φ)) z * _ = dividedTest ψ _
      rw [dividedTest_apply, dividedTest_apply, incl_apply le_top, ← hψ z hz]
      have hJi : roundJacobian f.symm (f (pt z)) = ground z /
          (ground (mobiusLocal a b c d z) * ‖deriv (mobiusLocal a b c d) z‖ ^ 2) := by
        apply (eq_div_iff (mul_ne_zero (ne_of_gt (ground_pos _)) hD)).mpr
        field_simp [ne_of_gt (ground_pos z)] at hJ
        nlinarith [hJ]
      rw [hfp] at hJi
      rw [hJi]
      have hDn : ‖deriv (mobiusLocal a b c d) z‖ ≠ 0 := fun h =>
        hD (by rw [h]; norm_num)
      field_simp [ne_of_gt (ground_pos z), ne_of_gt (ground_pos _),
        hDn]
    funext x
    have h := congrFun hcomp (f.symm x)
    simpa only [f.apply_symm_apply] using h
  rw [← sphereHOne_sphereTest, testTransport_spec f hf _ ht, heq, sphereHOne_sphereTest]

theorem chargedPullback_mobius (q : ℝ) (f : Sphere ≃ₜ Sphere) (H : HMinusOne)
    (hf : IsMobius f) : chargedPullback q f H = recoordinate q H f := by
  have hs := isMobius_smoothPositiveDiffeomorphism f hf
  obtain ⟨a, b, c, d, hd, he⟩ := hf
  have hconf := mobiusLocal_conf a b c d hd
  obtain ⟨P, hPs, hPi, hPj⟩ := exists_push hconf.diff hconf.inj
  have hK (φ : Test (mobiusWindow c d)) :
      scalarPlane (scalarPullback f H) (incl (mobiusWindow c d) ⊤ φ) = scalarPlane H (P φ) := by
    rw [scalarPlane_spec, scalarPlane_spec]
    change H (testTransport f _) = H _
    rw [mobius_test_transport f a b c d hd he φ (P φ) (hPj φ)]
  let r : Sphere → ℝ := fun x => q / 2 * Real.log (roundJacobian f x)
  have hr : Continuous r := continuous_const.mul
    ((roundJacobian_smooth hs.1).1.log (fun x => ne_of_gt (hs.2.2 x)))
  have hR : scalarPlane (sphereRegular r) = regular ⊤ (mobiusCorrection q a b c d) := by
    rw [sphereRegular_scalarPlane hr]
    ext φ
    have hc : Continuous (fun z => r (pt z)) := hr.comp OnePoint.continuous_coe
    rw [Lib.N25_2.regular_apply (hc.locallyIntegrable.locallyIntegrableOn _),
      Lib.N25_2.regular_apply ((mobiusCorrection_continuous q a b c d hd).locallyIntegrable.locallyIntegrableOn _)]
    apply integral_congr_ae
    filter_upwards [mobius_finite_domain_ae a b c d hd] with z hz
    rw [show r (pt z) = mobiusCorrection q a b c d z from mobius_charge_eq_on f a b c d hd he q hz]
  apply recoordinate_unique q H f ⟨a, b, c, d, hd, he⟩
  intro U V ψ hψ hψf
  have ho (z : ℂ) (hz : z ∈ points V) := frac_finite ((he (pt z)).symm.trans (hψf z hz))
  exact chart_transport q H (scalarPullback f H) (sphereRegular r) a b c d hd P hPs hPj
    hK hR hψ (fun z hz => (ho z hz).1) (fun z hz => (ho z hz).2.symm)

end CriticalFK.P48
