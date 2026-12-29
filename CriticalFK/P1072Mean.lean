import CriticalFK.P1072Outline
import IGBlueprint.Lib.N21_2KernelMean
import IGBlueprint.Lib.N21_2ConditionalGaussian

/-! Scalar Gaussian characters determine one measurable distributional mean,
including for records which are not themselves standard Borel spaces. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1072
open S10 P801 LQGMetric IGBlueprint.Lib.N21_2

section Kernel
variable {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Window}
    {h : Ω → Fld U} {r : Ω → X} {G : Set Ω} {W : Ω → Window}

/-- The scalar conditional law is recovered using rational multiples of each
ambient test. No support restriction on the test is introduced. -/
theorem scalar_kernel (hU : Bornology.IsBounded (points U))
    (hh : Measurable h) (hr : Measurable r)
    (hsub : ∀ᵐ ω ∂P.restrict G, W ω ≤ U)
    (hc : ScalarCharacters (MeasurableSpace.comap r inferInstance) P U G h W)
    (φ : Test U) :
    ∀ᵐ ω ∂P.restrict G,
      (condDistrib h r P (r ω)).map (fun f => f φ) =
        gaussianReal (P[fun ω => h ω φ | MeasurableSpace.comap r inferInstance] ω)
          (greenCov (points (W ω)) φ φ).toNNReal := by
  letI : StandardBorelSpace (Fld U) := LQGMetric.standardBorelSpace_distOn U
  letI : Nonempty (Fld U) := ⟨0⟩
  have hQ (a : ℚ) : ∀ᵐ ω ∂P.restrict G,
      (∫ f, cis ((a : ℝ) * f φ) ∂condDistrib h r P (r ω)) =
        charGaussian ((a : ℝ) *
          P[fun ω => h ω φ | MeasurableSpace.comap r inferInstance] ω)
          ((a : ℝ) ^ 2 * greenCov (points (W ω)) φ φ) := by
    let f : Fld U → ℂ := fun g => cis (g ((a : ℝ) • φ))
    have hf : Measurable f :=
      IGBlueprint.Lib.N27_1Fin.cis_cont.measurable.comp (LQGMetric.measurable_distOn_apply _)
    have hi : Integrable (fun ω => f (h ω)) P := by
      apply Integrable.of_bound (hf.comp hh).aestronglyMeasurable 1
      exact ae_of_all _ fun ω => (IGBlueprint.Lib.N27_1Fin.norm_cis_one _).le
    have he := condExp_ae_eq_integral_condDistrib hr hh.aemeasurable hf.stronglyMeasurable hi
    have hm := condExp_smul (μ := P) (a : ℝ) (fun ω => h ω φ)
      (MeasurableSpace.comap r inferInstance)
    filter_upwards [ae_restrict_of_ae he, hc ((a : ℝ) • φ), ae_restrict_of_ae hm]
      with ω he hc hm
    have hs : (fun ω => h ω ((a : ℝ) • φ)) = (a : ℝ) • (fun ω => h ω φ) := by
      funext ω
      simp only [map_smul, Pi.smul_apply, smul_eq_mul]
    have hv := P201.gv_smul (points (W ω)) φ (a : ℝ)
    change greenCov (points (W ω)) (((a : ℝ) • φ : Test U))
      (((a : ℝ) • φ : Test U)) =
        (a : ℝ) ^ 2 * greenCov (points (W ω)) φ φ at hv
    rw [hs, hm, Pi.smul_apply, smul_eq_mul, hv] at hc
    change P[fun ω => cis (h ω ((a : ℝ) • φ)) |
      MeasurableSpace.comap r inferInstance] ω = _ at he
    rw [← hc, he]
    apply integral_congr_ae
    exact ae_of_all _ fun g => by simp only [f, map_smul, smul_eq_mul]
  filter_upwards [ae_all_iff.2 hQ, hsub] with ω hq hs
  exact gaussian_of_rational_chars (LQGMetric.measurable_distOn_apply φ) _ _
    (P201.gv_nonneg hU hs φ) hq

/-- A Gaussian conditional kernel has a distributional mean; the existing
countable-coordinate construction is used only on the retained event. -/
theorem kernel_mean_version (hU : Bornology.IsBounded (points U))
    (hh : Measurable h) (hr : Measurable r)
    (hsub : ∀ᵐ ω ∂P.restrict G, W ω ≤ U)
    (hc : ScalarCharacters (MeasurableSpace.comap r inferInstance) P U G h W) :
    MeanVersion (MeasurableSpace.comap r inferInstance) P U G h := by
  letI : StandardBorelSpace (Fld U) := LQGMetric.standardBorelSpace_distOn U
  letI : Nonempty (Fld U) := ⟨0⟩
  refine ⟨fun ω => kernelMean U (condDistrib h r P) (r ω),
    (measurable_kernelMean U _).comp (comap_measurable r), ?_⟩
  intro φ
  obtain ⟨c, hc'⟩ := exists_comb_tendsto_all φ
  have hs (ψ : Test U) := scalar_kernel hU hh hr hsub hc ψ
  filter_upwards [ae_all_iff.2 fun j : CoordJ => hs (comb U j),
    ae_all_iff.2 fun n : ℕ => hs (comb U (c n) - φ), hs φ] with ω hC hD hφ
  exact kernelMean_test (fun j => ⟨_, _, hC j⟩) φ hφ c hc'
    (fun n => ⟨_, _, hD n⟩)

end Kernel

/-- A sub-sigma-algebra is a valid conditioning record even when it is not
countably generated: use the identity into the sample space with that sigma-algebra. -/
theorem meanVersion_of_scalar {Ω : Type} {J : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Window} {G : Set Ω} {h : Ω → Fld U} {W : Ω → Window}
    (hU : Bornology.IsBounded (points U)) (hJ : J ≤ mΩ) (hh : Measurable h)
    (hsub : ∀ᵐ ω ∂P.restrict G, W ω ≤ U)
    (hc : ScalarCharacters J P U G h W) : MeanVersion J P U G h := by
  let r : Ω → Ω := id
  have hr : @Measurable Ω Ω mΩ J r := hJ
  have he : MeasurableSpace.comap r J = J := MeasurableSpace.comap_id
  have hs : ScalarCharacters (MeasurableSpace.comap r J) P U G h W := by
    rw [he]
    exact hc
  have hm := @kernel_mean_version Ω Ω mΩ J P inferInstance U h r G W hU hh hr hsub hs
  rwa [he] at hm

end CriticalFK.P1072
