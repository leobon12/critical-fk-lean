import MoT.SrfLaws
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

noncomputable section
open MeasureTheory Set Topology IGBlueprint
open scoped Distributions ENNReal Classical

namespace CriticalFK.P10

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def testLp (φ : 𝓓((⊤ : Window), E)) : Lp E 2 (volume : Measure ℂ) :=
  (φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport).toLp φ

theorem testLp_coe (φ : 𝓓((⊤ : Window), E)) :
    testLp φ =ᵐ[volume] φ := MemLp.coeFn_toLp _

def testLpCLM : 𝓓((⊤ : Window), E) →L[ℝ] Lp E 2 (volume : Measure ℂ) := by
  refine TestFunction.mkCLM ℝ testLp ?_ ?_ ?_
  · intro φ ψ
    apply Lp.ext
    filter_upwards [testLp_coe (φ + ψ), Lp.coeFn_add (testLp φ) (testLp ψ),
      testLp_coe φ, testLp_coe ψ] with z h1 h2 h3 h4
    simp only [h1, h2, h3, h4, Pi.add_apply]
    rfl
  · intro c φ
    apply Lp.ext
    filter_upwards [testLp_coe (c • φ), Lp.coeFn_smul c (testLp φ),
      testLp_coe φ] with z h1 h2 h3
    simp only [h1, h2, h3, Pi.smul_apply]
    rfl
  · intro K hK
    let A : ContDiffMapSupportedIn ℂ E (⊤ : ℕ∞) K → Lp E 2 (volume : Measure ℂ) :=
      fun φ => testLp (TestFunction.ofSupportedIn hK φ)
    have ha : ∀ φ ψ, A (φ + ψ) = A φ + A ψ := by
      intro φ ψ
      apply Lp.ext
      filter_upwards [testLp_coe (TestFunction.ofSupportedIn hK (φ + ψ)),
        Lp.coeFn_add (A φ) (A ψ), testLp_coe (TestFunction.ofSupportedIn hK φ),
        testLp_coe (TestFunction.ofSupportedIn hK ψ)] with z h1 h2 h3 h4
      simp only [A, h1, h2, Pi.add_apply, h3, h4]
      rfl
    have hs : ∀ (c : ℝ) φ, A (c • φ) = c • A φ := by
      intro c φ
      apply Lp.ext
      filter_upwards [testLp_coe (TestFunction.ofSupportedIn hK (c • φ)),
        Lp.coeFn_smul c (A φ), testLp_coe (TestFunction.ofSupportedIn hK φ)] with z h1 h2 h3
      simp only [A, h1, h2, Pi.smul_apply, h3]
      rfl
    let v : Lp ℝ 2 (volume : Measure ℂ) :=
      indicatorConstLp 2 K.isCompact.measurableSet K.isCompact.measure_lt_top.ne 1
    have hv : v =ᵐ[volume] (K : Set ℂ).indicator (fun _ => (1 : ℝ)) :=
      indicatorConstLp_coeFn
    have hb : ∃ (s : Finset ℕ) (C : ℝ), 0 ≤ C ∧ ∀ φ,
        ‖A φ‖ ≤ C * (s.sup fun i => N[ℝ; E]_{K, i}) φ := by
      refine ⟨{0}, ‖v‖, norm_nonneg _, fun φ => ?_⟩
      simp only [Finset.sup_singleton]
      let c := N[ℝ; E]_{K, 0} φ
      have hc : 0 ≤ c := apply_nonneg _ _
      calc
        ‖A φ‖ ≤ ‖c • v‖ := by
          apply Lp.norm_le_norm_of_ae_le
          filter_upwards [testLp_coe (TestFunction.ofSupportedIn hK φ),
            Lp.coeFn_smul c v, hv] with z h1 h2 h3
          change ‖testLp (TestFunction.ofSupportedIn hK φ) z‖ ≤ _
          rw [h1, h2, Pi.smul_apply, h3]
          by_cases hz : z ∈ (K : Set ℂ)
          · simpa [Set.indicator_of_mem hz, Real.norm_eq_abs, abs_of_nonneg hc] using
              (ContDiffMapSupportedIn.norm_apply_le_seminorm ℝ (f := φ) (x := z))
          · simp [Set.indicator_of_notMem hz, φ.zero_on_compl hz]
        _ = ‖v‖ * c := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc, mul_comm]
    exact (ContDiffMapSupportedIn.mkCLMtoNormedSpace ℝ A ha hs hb).continuous

@[simp] theorem testLpCLM_apply (φ : 𝓓((⊤ : Window), E)) : testLpCLM φ = testLp φ := rfl

def mulTestCLM (g : ℂ → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) : PlaneTest →L[ℝ] PlaneTest :=
  TestFunction.limitCLM ℝ
    (fun φ => ⟨fun z => φ z * g z, φ.contDiff.mul hg,
      φ.hasCompactSupport.mul_right, tsupport_mul_subset_left.trans φ.tsupport_subset⟩)
    (fun _K hK => (TestFunction.ofSupportedInCLM ℝ hK).comp
      (ContDiffMapSupportedIn.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℝ) hg))
    (fun _ _ _ => rfl)

@[simp] theorem mulTestCLM_apply (g : ℂ → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (φ : PlaneTest) (z : ℂ) : mulTestCLM g hg φ z = φ z * g z := rfl

end CriticalFK.P10
