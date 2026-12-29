import CriticalFK.P204SlitMean
import IGBlueprint.Lib.N21_2PointTestCov

/-! Exact test transport through a spherical half-plane chart. The finite
coordinate image can omit one point of the half-plane. That point has zero
Dirichlet capacity and does not change the covariance of the pushed tests. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology LQGMetric IGBlueprint
open SupercriticalConformalCovariance
open InteractingSLE.GFF (testIncl coe_testIncl)

namespace CriticalFK.P204

theorem finHalf_eq_or_punctured {f : SphereMap} {V : Region}
    (hf : Extended f half V) :
    finHalf f = H ∨ ∃ w : ℂ, w ∈ H ∧ finHalf f = H \ {w} := by
  by_cases hp : pole ∈ V
  · obtain ⟨_, ⟨w, hw, rfl⟩, he⟩ := hf.1.2.2.1.surjOn hp
    refine Or.inr ⟨w, hw, ?_⟩
    ext z
    change (z ∈ H ∧ f (pt z) ≠ pole) ↔ z ∈ H ∧ z ∉ {w}
    constructor
    · rintro ⟨hz, hn⟩
      refine ⟨hz, ?_⟩
      rintro rfl
      exact hn he
    · rintro ⟨hz, hn⟩
      refine ⟨hz, fun h => hn ?_⟩
      exact OnePoint.coe_injective
        (hf.1.2.2.1.injOn ⟨z, hz, rfl⟩ ⟨w, hw, rfl⟩ (h.trans he.symm))
  · left
    ext z
    exact ⟨fun hz => hz.1, fun hz =>
      ⟨hz, fun h => hp (h ▸ hf.1.2.2.1.mapsTo ⟨z, hz, rfl⟩)⟩⟩

theorem finHalf_green {f : SphereMap} {V : Region}
    (hf : Extended f half V) (φ ψ : HTest)
    (hφ : tsupport (φ : ℂ → ℝ) ⊆ finHalf f)
    (hψ : tsupport (ψ : ℂ → ℝ) ⊆ finHalf f) :
    greenCov (finHalf f) φ ψ = greenCov H φ ψ := by
  rcases finHalf_eq_or_punctured hf with he | ⟨w, _, he⟩
  · rw [he]
  · rw [he] at hφ hψ ⊢
    exact (Lib.N21_2.greenCov_remove_point hWin.isOpen w φ ψ
      (fun hw => (hφ hw).2 rfl) (fun hw => (hψ hw).2 rfl)).symm

theorem halfCoord_bijection {f : SphereMap} {V : Region}
    (hf : Extended f half V) :
    IsConformalBijection (halfCoord f)
      (⟨pt ⁻¹' V, hf.1.2.1.1.preimage OnePoint.continuous_coe⟩ : Window)
      (⟨finHalf f, finHalf_open hf⟩ : Window) :=
  ⟨halfCoord_diff hf, by
    change BijOn (halfCoord f) (pt ⁻¹' V) (finHalf f)
    rw [← halfCoord_image hf]
    exact (halfCoord_inj hf).bijOn_image⟩

/-- Every physical test has a genuine half-plane push, with its exact
Jacobian, mean pairing and full half-plane Green covariance. -/
theorem halfChart_test_transport {f : SphereMap} {V : Region}
    (hf : Extended f half V) (U : Window) (hU : points U = pt ⁻¹' V)
    (c : ℝ) :
    ∃ P : Test U → HTest,
      (∀ φ, tsupport (P φ : ℂ → ℝ) ⊆ finHalf f) ∧
      (∀ h φ, pullAdd U (halfCoord f) (fun _ => c) h φ =
        h (P φ) + c * mass φ) ∧
      (∀ (m : ℂ → ℝ) (φ : Test U),
        (∫ w, m w * P φ w) = ∫ z, m (halfCoord f z) * φ z) ∧
      (∀ φ ψ, greenCov H (P φ) (P ψ) = greenCov (points U) φ ψ) := by
  have hd : DifferentiableOn ℂ (halfCoord f) (points U) := hU ▸ halfCoord_diff hf
  have hi : InjOn (halfCoord f) (points U) := hU ▸ halfCoord_inj hf
  have hm : MapsTo (halfCoord f) (points U) (points hWin) :=
    fun z hz => (halfCoord_spec hf (show z ∈ pt ⁻¹' V by rw [← hU]; exact hz)).1
  obtain ⟨P, hPs, hPe, hPi, hPj⟩ :=
    Lib.N4_6FieldCompose.pullAdd_rule hd hi hm (continuousOn_const (c := c))
  have him : halfCoord f '' points U = finHalf f := by rw [hU, halfCoord_image hf]
  have hPfin : ∀ φ, tsupport (P φ : ℂ → ℝ) ⊆ finHalf f :=
    fun φ => him ▸ hPs φ
  refine ⟨P, hPfin, ?_, hPi, ?_⟩
  · intro h φ
    rw [hPe, integral_const_mul]
    rfl
  · intro φ ψ
    let W : Window := ⟨finHalf f, finHalf_open hf⟩
    have hbij : IsConformalBijection (halfCoord f) U W :=
      ⟨hd, by
        change BijOn (halfCoord f) (points U) (finHalf f)
        rw [← him]
        exact hi.bijOn_image⟩
    have he (ξ : Test U) : (P ξ : ℂ → ℝ) = confPushTest hbij ξ := by
      let Q : HTest := testIncl W hWin (confPushTest hbij ξ)
      have hQ : P ξ = Q := by
        apply Lib.N9_5.push_unique
          (fun z hz => QuantumZipper.CA.deriv_ne_zero_of_injOn U.isOpen hd hi hz)
          ξ (hPs ξ)
        · change tsupport (testIncl W hWin (confPushTest hbij ξ) : ℂ → ℝ) ⊆ _
          rw [him, coe_testIncl (show W ≤ hWin from fun _ hz => hz.1)]
          exact (confPushTest hbij ξ).tsupport_subset
        · exact hPj ξ
        · intro z hz
          change testIncl W hWin (confPushTest hbij ξ) (halfCoord f z) * _ = _
          rw [coe_testIncl (show W ≤ hWin from fun _ hz => hz.1)]
          exact Lib.N9_5Fin.confPush_val hbij ξ hz
      exact (congrArg (fun η : HTest => (η : ℂ → ℝ)) hQ).trans
        (coe_testIncl (show W ≤ hWin from fun _ hz => hz.1) _)
    rw [← finHalf_green hf (P φ) (P ψ) (hPfin φ) (hPfin ψ), he φ, he ψ]
    exact ZBConformal.zeroGFFTestCov_conformal hbij φ ψ

end CriticalFK.P204
