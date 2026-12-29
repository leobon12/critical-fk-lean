import CriticalFK.S01DefsLocal
import Mathlib.Probability.Kernel.MeasurableIntegral
import QuantumZipper.Proofs.LQG.GoodSample

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P42
open CriticalFK.S01

/-- Jointly measurable integrands supported on a set of almost surely finite mass. -/
theorem aemeasurable_random_integral {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure ℂ} (hN : Measurable N) {K : Set ℂ} (hK : MeasurableSet K)
    {H : Ω × ℂ → ℝ} (hH : Measurable H)
    (hzero : ∀ ω z, z ∉ K → H (ω, z) = 0)
    (hfin : ∀ᵐ ω ∂P, N ω K < ⊤) :
    AEMeasurable (fun ω => ∫ z, H (ω, z) ∂N ω) P := by
  classical
  let κ (n : ℕ) : Kernel Ω ℂ :=
    ⟨fun ω => if N ω K ≤ (n : ℝ≥0∞) then (N ω).restrict K else 0, by
      apply Measure.measurable_of_measurable_coe
      intro B hB
      have hif : MeasurableSet {ω | N ω K ≤ (n : ℝ≥0∞)} := measurableSet_le ((Measure.measurable_coe hK).comp hN)
        (measurable_const (a := (n : ℝ≥0∞)))
      have hR : Measurable (fun ω => ((N ω).restrict K) B) := by
        simp only [Measure.restrict_apply hB]
        exact (Measure.measurable_coe (hB.inter hK)).comp hN
      convert hR.ite hif (measurable_const (a := (0 : ℝ≥0∞))) using 1
      funext ω
      split_ifs <;> rfl
      exact Classical.decPred _⟩
  have hκ (n : ℕ) : IsFiniteKernel (κ n) := by
    refine ⟨(n : ℝ≥0∞), ENNReal.natCast_lt_top n, fun ω => ?_⟩
    change (if N ω K ≤ (n : ℝ≥0∞) then (N ω).restrict K else 0) univ ≤ n
    split_ifs with hn
    · simpa using hn
    · simp
  have hmeas (n : ℕ) : Measurable (fun ω => ∫ z, H (ω, z) ∂κ n ω) := by
    letI := hκ n
    exact (hH.stronglyMeasurable.integral_kernel_prod_right' (κ := κ n)).measurable
  apply aemeasurable_of_tendsto_metrizable_ae atTop (fun n => (hmeas n).aemeasurable)
  filter_upwards [hfin] with ω hω
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hω.ne
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop n] with m hm
  have hle : N ω K ≤ (m : ℝ≥0∞) := hn.le.trans (by exact_mod_cast hm)
  change (∫ z, H (ω, z) ∂N ω) =
    ∫ z, H (ω, z) ∂(if N ω K ≤ (m : ℝ≥0∞) then (N ω).restrict K else 0)
  rw [if_pos hle]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero (hzero ω)).symm

/-- Compact test integrals of random positive weights are measurable. -/
theorem aemeasurable_weighted_integral {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Window} {N : Ω → Measure ℂ} (hN : Measurable N)
    {F : Ω → ℂ → ℝ} (hF : Measurable (fun x : Ω × ℂ => F x.1 x.2))
    (hlocal : ∀ᵐ ω ∂P, LocalMeasure U (N ω)) (γ : ℝ)
    (φ : C(ℂ, ℝ)) (hφ : TestIn U φ) :
    AEMeasurable (fun ω => ∫ z, φ z ∂(N ω).withDensity
      (fun z => ENNReal.ofReal (Real.exp (γ * F ω z)))) P := by
  have he (ω : Ω) : (∫ z, φ z ∂(N ω).withDensity
      (fun z => ENNReal.ofReal (Real.exp (γ * F ω z)))) =
      ∫ z, Real.exp (γ * F ω z) * φ z ∂N ω :=
    QuantumZipper.GoodSample.integral_withDensity_ofReal
    (((hF.comp (f := fun z : ℂ => (ω, z))
      (measurable_const.prodMk measurable_id)).const_mul γ).exp)
    (fun _ => (Real.exp_pos _).le) (φ : ℂ → ℝ) (μ := N ω)
  simp_rw [he]
  apply aemeasurable_random_integral hN hφ.1.measurableSet
    (((hF.const_mul γ).exp).mul (φ.continuous.measurable.comp measurable_snd))
  · intro ω z hz
    change Real.exp (γ * F ω z) * φ z = 0
    rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]
  · exact hlocal.mono fun ω hω => hω.2 _ hφ.1 hφ.2

end CriticalFK.P42
