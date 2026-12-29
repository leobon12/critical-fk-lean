import CriticalFK.ST2Sobolev
import IGBlueprint.Lib.N40_4FinPsh

noncomputable section
open MeasureTheory Set Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P10
open ST2

theorem complex_dual_norm_sq (L : ℂ →L[ℝ] ℝ) :
    ‖L‖ ^ 2 = (L 1) ^ 2 + (L Complex.I) ^ 2 := by
  simpa [Complex.coe_orthonormalBasisOneI, Fin.sum_univ_two] using
    Complex.orthonormalBasisOneI.norm_dual L

theorem test_mass_integrable (φ : PlaneTest) : Integrable (fun z => ground z * φ z ^ 2) :=
  (ground_continuous.mul (φ.continuous.pow 2)).integrable_of_hasCompactSupport
    (by
      simp only [pow_two]
      exact φ.hasCompactSupport.mul_right.mul_left)

theorem test_gradient_integrable (φ : PlaneTest) :
    Integrable (fun z => ‖fderiv ℝ (fun w => φ w) z‖ ^ 2) :=
  ((φ.contDiff.continuous_fderiv (by simp)).norm.pow 2).integrable_of_hasCompactSupport
    (by
      simp only [pow_two]
      exact (φ.hasCompactSupport.fderiv (𝕜 := ℝ)).norm.mul_right)

theorem hOneTest_norm_energy (φ : PlaneTest) :
    ‖hOneTest φ‖ ^ 2 =
      (∫ z : ℂ, ground z * φ z ^ 2) + ∫ z : ℂ, ‖fderiv ℝ (fun w => φ w) z‖ ^ 2 := by
  rw [← integral_add (test_mass_integrable φ) (test_gradient_integrable φ), hOneTest_norm]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z => by
    dsimp only
    rw [complex_dual_norm_sq]
    ring

theorem weighted_multiplier_energy (w : ℂ → ℝ) (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (M N : ℝ) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hm : ∀ z, w z ^ 2 ≤ M) (hn : ∀ z, ‖fderiv ℝ w z‖ ^ 2 ≤ N * ground z)
    (φ : PlaneTest) :
    ‖hOneTest (mulTestCLM w hw φ)‖ ^ 2 ≤ (3 * M + 2 * N) * ‖hOneTest φ‖ ^ 2 := by
  let ψ := mulTestCLM w hw φ
  have hd (z : ℂ) : fderiv ℝ (fun x => ψ x) z =
      φ z • fderiv ℝ w z + w z • fderiv ℝ (fun x => φ x) z := by
    change fderiv ℝ (fun x => φ x * w x) z = _
    exact fderiv_mul (φ.contDiff.differentiable (by simp) z) (hw.differentiable (by simp) z)
  have hb (z : ℂ) : ground z * ψ z ^ 2 + ‖fderiv ℝ (fun x => ψ x) z‖ ^ 2 ≤
      (3 * M + 2 * N) * (ground z * φ z ^ 2 + ‖fderiv ℝ (fun x => φ x) z‖ ^ 2) := by
    have hg : 0 ≤ ground z := (ground_pos z).le
    have h1 := mul_le_mul_of_nonneg_left (hm z) (show 0 ≤ ground z * φ z ^ 2 by positivity)
    have h2 := mul_le_mul_of_nonneg_left (hn z) (sq_nonneg (φ z))
    have h3 := mul_le_mul_of_nonneg_left (hm z) (sq_nonneg ‖fderiv ℝ (fun x => φ x) z‖)
    have h4 : ‖fderiv ℝ (fun x => ψ x) z‖ ^ 2 ≤
        2 * (φ z ^ 2 * ‖fderiv ℝ w z‖ ^ 2) +
        2 * (w z ^ 2 * ‖fderiv ℝ (fun x => φ x) z‖ ^ 2) := by
      rw [hd]
      have he := norm_add_le (φ z • fderiv ℝ w z) (w z • fderiv ℝ (fun x => φ x) z)
      have hsq := sq_le_sq₀ (norm_nonneg _) (by positivity) |>.mpr he
      simp only [norm_smul, Real.norm_eq_abs, add_sq, mul_pow, sq_abs] at hsq
      have hs := sq_nonneg (|φ z| * ‖fderiv ℝ w z‖ - |w z| * ‖fderiv ℝ (fun x => φ x) z‖)
      simp only [sub_sq, mul_pow, sq_abs] at hs
      nlinarith [hs]
    change ground z * (φ z * w z) ^ 2 + _ ≤ _
    nlinarith [mul_nonneg hM (mul_nonneg hg (sq_nonneg (φ z))),
      mul_nonneg hN (sq_nonneg ‖fderiv ℝ (fun x => φ x) z‖)]
  rw [hOneTest_norm_energy, hOneTest_norm_energy,
    ← integral_add (test_mass_integrable ψ) (test_gradient_integrable ψ),
    ← integral_add (test_mass_integrable φ) (test_gradient_integrable φ), ← integral_const_mul]
  exact integral_mono ((test_mass_integrable ψ).add (test_gradient_integrable ψ))
    (((test_mass_integrable φ).add (test_gradient_integrable φ)).const_mul _) hb

theorem conformal_test_energy {V : Window} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (points V)) (hi : InjOn f (points V))
    (φ ψ : PlaneTest) (hφ : tsupport φ ⊆ points V) (hψ : tsupport ψ ⊆ f '' points V)
    (he : ∀ z ∈ points V, φ z = ψ (f z)) :
    (∫ z : ℂ, ‖fderiv ℝ (fun w => φ w) z‖ ^ 2) =
      ∫ z : ℂ, ‖fderiv ℝ (fun w => ψ w) z‖ ^ 2 := by
  let φV : LQGMetric.MarkovZB.zsSub (points V) :=
    ⟨φ, φ.contDiff, φ.hasCompactSupport, hφ⟩
  let ψT : LQGMetric.MarkovZB.zsSub (Set.univ : Set ℂ) :=
    ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, subset_univ _⟩
  have hP : IGBlueprint.Lib.N40_4Fin.Pulled f V φV ψT := ⟨he, hψ⟩
  have hh := hP.energy hf hi
  exact mul_left_cancel₀ (inv_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero)) hh

theorem dividedTest_tsupport (φ : PlaneTest) : tsupport (dividedTest φ) = tsupport φ := by
  apply congrArg closure
  ext z
  simp only [Function.mem_support, dividedTest_apply]
  exact ⟨fun h h0 => h (by rw [h0, zero_div]),
    fun h => div_ne_zero h (ne_of_gt (ground_pos z))⟩

theorem conformal_push_bound {V : Window} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (points V)) (hi : InjOn f (points V))
    (w : ℂ → ℝ) (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (M N : ℝ) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hm : ∀ z, |w z| ≤ M) (hn : ∀ z, ‖fderiv ℝ w z‖ ^ 2 ≤ N * ground z)
    (φ ψ : PlaneTest) (hφ : tsupport φ ⊆ points V) (hψ : tsupport ψ ⊆ f '' points V)
    (he : ∀ z ∈ points V, dividedTest ψ (f z) = dividedTest φ z * w z)
    (hint : ∫ z, dividedTest ψ z * ψ z = ∫ z, dividedTest ψ (f z) * φ z) :
    ‖hOneTest (dividedTest ψ)‖ ^ 2 ≤
      (M + 3 * M ^ 2 + 2 * N) * ‖hOneTest (dividedTest φ)‖ ^ 2 := by
  let η := dividedTest φ
  let u := dividedTest ψ
  let v := mulTestCLM w hw η
  have hv : tsupport v ⊆ points V := by
    apply (tsupport_mul_subset_left (f := (η : ℂ → ℝ)) (g := w)).trans
    rw [dividedTest_tsupport]
    exact hφ
  have hu : tsupport u ⊆ f '' points V := by rw [dividedTest_tsupport]; exact hψ
  have he' := conformal_test_energy hf hi v u hv hu (fun z hz => (he z hz).symm)
  have hmult := weighted_multiplier_energy w hw (M ^ 2) N (sq_nonneg _) hN
    (fun z => by simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hM).mpr (hm z)) hn η
  have mass : (∫ z, ground z * u z ^ 2) = ∫ z, ground z * η z ^ 2 * w z := by
    calc
      _ = ∫ z, u z * ψ z := by
        apply integral_congr_ae
        filter_upwards [] with z
        simp only [u, dividedTest_apply]
        field_simp
      _ = ∫ z, u (f z) * φ z := hint
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [] with z
        by_cases hz : z ∈ points V
        · rw [he z hz]
          simp only [η, dividedTest_apply]
          field_simp
        · have h0 : φ z = 0 := image_eq_zero_of_notMem_tsupport (fun h => hz (hφ h))
          simp [η, dividedTest_apply, h0]
  have hmass : (∫ z, ground z * u z ^ 2) ≤ M * ∫ z, ground z * η z ^ 2 := by
    rw [mass, ← integral_const_mul]
    apply integral_mono
    · exact (ground_continuous.mul ((η.continuous.pow 2))).mul hw.continuous
        |>.integrable_of_hasCompactSupport (by
          simp only [pow_two]
          exact η.hasCompactSupport.mul_right.mul_left.mul_right)
    · exact (test_mass_integrable η).const_mul _
    · intro z
      have hg : 0 ≤ ground z * η z ^ 2 := mul_nonneg (ground_pos z).le (sq_nonneg _)
      nlinarith [mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hm z)) hg]
  have hvgrad : (∫ z, ‖fderiv ℝ (fun x => v x) z‖ ^ 2) ≤ ‖hOneTest v‖ ^ 2 := by
    rw [hOneTest_norm_energy]
    have h0 : 0 ≤ ∫ z, ground z * v z ^ 2 := integral_nonneg (fun z => mul_nonneg (ground_pos z).le (sq_nonneg _))
    linarith
  have hηmass : (∫ z, ground z * η z ^ 2) ≤ ‖hOneTest η‖ ^ 2 := by
    rw [hOneTest_norm_energy]
    have h0 : 0 ≤ ∫ z, ‖fderiv ℝ (fun x => η x) z‖ ^ 2 := integral_nonneg (fun _ => sq_nonneg _)
    linarith
  rw [hOneTest_norm_energy]
  have hm' := mul_le_mul_of_nonneg_left hηmass hM
  change _ + (∫ z, ‖fderiv ℝ (fun x => u x) z‖ ^ 2) ≤ _
  rw [← he']
  nlinarith [hmass, hm', hvgrad, hmult]

end CriticalFK.P10
