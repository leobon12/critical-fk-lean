import CriticalFK.P25Push
import IGBlueprint.Lib.N5_3FinKer

/-! P25, existence: the law of the field given a random open set and a random mean, as a kernel. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open IGBlueprint.Lib
open QuantumZipper (zeroGFFTestCov)
open InteractingSLE.Restart (RatComb ratComb)
open scoped ENNReal Classical
namespace CriticalFK.P25

/-- The characters at countably many tests. -/
def chs (ν : ProbabilityMeasure HField) (k : RatComb) : ℂ :=
  ∫ u, Complex.exp (Complex.I * (u (ratComb hWin k) : ℂ)) ∂(ν : Measure HField)

theorem chs_embedding : MeasurableEmbedding chs := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have : Nonempty HField := ⟨0⟩
  have : StandardBorelSpace (ProbabilityMeasure HField) :=
    InteractingSLE.Exist.Param12.ProbabilityMeasure.standardBorelSpace
  have hm : Measurable chs := measurable_pi_iff.2 fun k =>
    N5_3Fin.measurable_integral_law (InteractingSLE.GFF.measurable_exp_I_mul
      (LQGMetric.measurable_distOn_apply _))
  refine hm.measurableEmbedding fun μ ν h => Subtype.ext ?_
  have h1 : IsProbabilityMeasure (μ : Measure HField) := μ.2
  have h2 : IsProbabilityMeasure (ν : Measure HField) := ν.2
  exact @InteractingSLE.Restart.ext_of_integral_cexp_ratComb hWin (μ : Measure HField) (ν : Measure HField)
    ⟨by rw [h1.measure_univ]; exact ENNReal.one_lt_top⟩ ⟨by rw [h2.measure_univ]; exact ENNReal.one_lt_top⟩ fun k => congrFun h k

theorem exists_law {D : Set ℂ} (hD : IsOpen D) (hDH : D ⊆ H) {m : ℂ → ℝ} (hm : Measurable m) {B : ℝ}
    (hB : ∀ z, |m z| ≤ B) : ∃ ν : ProbabilityMeasure HField, ∀ Φ : HTest,
      ∫ u, Complex.exp (Complex.I * (u Φ : ℂ)) ∂(ν : Measure HField) = gc D m Φ := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hl : LocallyIntegrableOn (D.indicator m) (points hWin) := by
    refine LocallyIntegrable.locallyIntegrableOn ?_ _
    refine (locallyIntegrable_const B).mono (hm.indicator hD.measurableSet).aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hB0]
    by_cases hz : z ∈ D
    · rw [indicator_of_mem hz]; exact hB z
    · rw [indicator_of_notMem hz, abs_zero]; exact hB0
  obtain ⟨ν, h1, h2, -⟩ := N4_5K.exists_gLaw (U := ⟨D, hD⟩) hDH hl
  refine ⟨⟨ν, h1⟩, fun Φ => (h2 Φ).trans ?_⟩
  unfold N4_5K.gCF gc
  rw [← integral_indicator hD.measurableSet]
  have e : (fun z => D.indicator m z * Φ z) = D.indicator fun z => m z * Φ z := by
    funext z
    by_cases hz : z ∈ D
    · rw [indicator_of_mem hz, indicator_of_mem hz]
    · rw [indicator_of_notMem hz, indicator_of_notMem hz, zero_mul]
  rw [e]; rfl

/-- **The kernel of the field laws.** -/
theorem exists_kernel {Ω : Type} [MeasurableSpace Ω] {D : Ω → Set ℂ} {m : Ω → ℂ → ℝ} {B : ℝ}
    (hD : ∀ ω, IsOpen (D ω) ∧ D ω ⊆ H) (hm : ∀ ω, Measurable (m ω)) (hB : ∀ ω z, |m ω z| ≤ B)
    (hc : ∀ Φ : HTest, Measurable fun ω => gc (D ω) (m ω) Φ) :
    ∃ N : Kernel Ω HField, IsMarkovKernel N ∧ ∀ ω (Φ : HTest),
      ∫ u, Complex.exp (Complex.I * (u Φ : ℂ)) ∂N ω = gc (D ω) (m ω) Φ := by
  choose G hG using fun ω => exists_law (hD ω).1 (hD ω).2 (hm ω) (hB ω)
  have hGm : Measurable G := by
    refine chs_embedding.measurable_comp_iff.1 (measurable_pi_iff.2 fun k => ?_)
    have e : (fun ω => (chs ∘ G) ω k) = fun ω => gc (D ω) (m ω) (ratComb hWin k) :=
      funext fun ω => hG ω _
    rw [e]; exact hc _
  exact ⟨⟨fun ω => (G ω : Measure HField), measurable_subtype_coe.comp hGm⟩, ⟨fun ω => (G ω).2⟩, hG⟩

end CriticalFK.P25
