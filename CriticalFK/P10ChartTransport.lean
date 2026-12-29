import CriticalFK.P10Push
import CriticalFK.P10Regular

noncomputable section
open MeasureTheory Set Topology Filter IGBlueprint
open scoped Classical
namespace CriticalFK.P10
open ST2 Lib.N2_3R Lib.N4_6FieldCompose

theorem chart_deriv_eq {V : Window} {f g : ℂ → ℂ}
    (he : EqOn f g (points V)) {z : ℂ} (hz : z ∈ points V) : deriv f z = deriv g z :=
  (show f =ᶠ[𝓝 z] g from Filter.mem_of_superset (V.isOpen.mem_nhds hz) he).deriv_eq

theorem push_nested {V W U : Window} {f g : ℂ → ℂ}
    (hd : DifferentiableOn ℂ f (points V)) (hi : InjOn f (points V))
    (hWV : W ≤ V) (he : EqOn g f (points W))
    (P : Test V →ₗ[ℝ] PlaneTest)
    (hPs : ∀ φ, tsupport (P φ : ℂ → ℝ) ⊆ f '' points V)
    (hPj : ∀ (φ : Test V), ∀ z ∈ points V, P φ (f z) * ‖deriv f z‖ ^ 2 = φ z)
    (φ : Test W) (ψ : Test U) (hψs : tsupport ψ ⊆ g '' points W)
    (hψj : ∀ z ∈ points W, ψ (g z) * ‖deriv g z‖ ^ 2 = φ z) :
    P (incl W V φ) = incl U ⊤ ψ := by
  have hs : tsupport (incl U ⊤ ψ : ℂ → ℝ) ⊆ f '' points V := by
    rw [show (incl U ⊤ ψ : ℂ → ℝ) = ψ from funext (incl_apply le_top ψ)]
    intro y hy
    obtain ⟨z, hz, rfl⟩ := hψs hy
    exact ⟨z, hWV hz, (he hz).symm⟩
  apply push_ext hd hi (hPs _) hs
  intro z hz
  rw [hPj _ z hz, incl_apply hWV, incl_apply le_top]
  by_cases hzW : z ∈ points W
  · rw [← he hzW, ← chart_deriv_eq he hzW]
    exact (hψj z hzW).symm
  · have h0 : φ z = 0 := image_eq_zero_of_notMem_tsupport (fun h => hzW (φ.tsupport_subset h))
    have h1 : ψ (f z) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro h
      obtain ⟨y, hy, hye⟩ := hψs h
      rw [he hy] at hye
      have hyz := hi (hWV hy) hz hye
      exact hzW (hyz ▸ hy)
    simp only [h0, h1, zero_mul]

theorem background_continuous (q : ℝ) :
    Continuous (fun z : ℂ => (q / 2) * Real.log (ground z)) :=
  continuous_const.mul (ground_continuous.log (fun z => ne_of_gt (ground_pos z)))

theorem localField_apply (q : ℝ) (H : HMinusOne) (φ : PlaneTest) :
    localField q H φ = scalarPlane H φ + ∫ z, ((q / 2) * Real.log (ground z)) * φ z := by
  change scalarPlane H φ + regular ⊤ _ φ = _
  rw [Lib.N25_2.regular_apply ((background_continuous q).locallyIntegrable.locallyIntegrableOn _)]

theorem chart_transport (q : ℝ) (H K R : HMinusOne) (a b c d : ℂ)
    (hdet : a * d - b * c ≠ 0)
    (P : Test (mobiusWindow c d) →ₗ[ℝ] PlaneTest)
    (hPs : ∀ φ, tsupport (P φ : ℂ → ℝ) ⊆ mobiusLocal a b c d '' points (mobiusWindow c d))
    (hPj : ∀ (φ : Test (mobiusWindow c d)), ∀ z ∈ points (mobiusWindow c d),
      P φ (mobiusLocal a b c d z) * ‖deriv (mobiusLocal a b c d) z‖ ^ 2 = φ z)
    (hK : ∀ φ : Test (mobiusWindow c d),
      scalarPlane K (incl (mobiusWindow c d) ⊤ φ) = scalarPlane H (P φ))
    (hR : scalarPlane R = regular ⊤ (mobiusCorrection q a b c d))
    {U W : Window} {g : ℂ → ℂ} (hg : MoT.Conf g W U)
    (hWV : W ≤ mobiusWindow c d) (he : EqOn g (mobiusLocal a b c d) (points W)) :
    PullAdd g (fun z => q * Real.log ‖deriv g z‖)
      (restrictField U (localField q H)) (restrictField W (localField q (K + R))) := by
  let V := mobiusWindow c d
  let f := mobiusLocal a b c d
  let bkg := fun z : ℂ => (q / 2) * Real.log (ground z)
  let r := mobiusCorrection q a b c d
  have hf := mobiusLocal_conf a b c d hdet
  have hr := mobiusCorrection_continuous q a b c d hdet
  have hb := background_continuous q
  have hc : ContinuousOn (fun z => q * Real.log ‖deriv g z‖) (points W) := by
    apply continuousOn_const.mul
    apply ContinuousOn.log
    · exact (hg.1.deriv W.isOpen).continuousOn.norm
    · intro z hz
      exact norm_ne_zero_iff.mpr (QuantumZipper.CA.deriv_ne_zero_of_injOn W.isOpen hg.1 hg.inj hz)
  obtain ⟨Q, hQs, -, hQi, hQj⟩ := pullAdd_rule hg.1 hg.inj hg.maps hc
  intro φ
  refine ⟨Q φ, hQs φ, hQj φ, ?_⟩
  have hPush := push_nested hf.1 hf.inj hWV he P hPs hPj φ (Q φ) (hQs φ) (hQj φ)
  have hIncl : incl V ⊤ (incl W V φ) = incl W ⊤ φ := by
    ext z
    simp only [incl_apply le_top]
    exact incl_apply (show W ≤ V from hWV) φ z
  have hPair : scalarPlane K (incl W ⊤ φ) = scalarPlane H (incl U ⊤ (Q φ)) := by
    rw [← hIncl, hK, hPush]
  rw [restrictField_apply le_top, restrictField_apply le_top,
    asTest_eq le_top, asTest_eq le_top, localField_apply, localField_apply,
    scalarPlane_add, hR]
  change scalarPlane K (incl W ⊤ φ) + regular ⊤ r (incl W ⊤ φ) + _ = _
  rw [Lib.N25_2.regular_apply (hr.locallyIntegrable.locallyIntegrableOn _), hPair]
  simp only [incl_apply le_top]
  rw [hQi]
  have hEq : (fun z => r z * φ z + bkg z * φ z) =
      (fun z => bkg (g z) * φ z + (q * Real.log ‖deriv g z‖) * φ z) := by
    funext z
    by_cases hz : z ∈ points W
    · have hj := mobiusCorrection_eq q a b c d z hdet (hWV hz)
      rw [← he hz, ← chart_deriv_eq he hz] at hj
      dsimp only [r, bkg]
      linear_combination φ z * hj
    · have h0 : φ z = 0 := image_eq_zero_of_notMem_tsupport (fun h => hz (φ.tsupport_subset h))
      simp only [h0, mul_zero, add_zero]
  have hri := integrable_mul_test hr.continuousOn φ
  have hbi := integrable_mul_test hb.continuousOn φ
  have hfbi := integrable_mul_test (hb.comp_continuousOn hg.1.continuousOn) φ
  have hci := integrable_mul_test hc φ
  change Integrable (fun z => bkg (g z) * φ z) at hfbi
  rw [add_assoc, ← integral_add hri hbi, hEq, integral_add hfbi hci]
  ring

end CriticalFK.P10
