import CriticalFK.P562Probability
import CriticalFK.P309Fiber

noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P562
open I01

theorem normalized_atom_pos {A : Type*} [MeasurableSpace A]
    [MeasurableSingletonClass A] (w : A → ℝ≥0∞) (a cemetery : A)
    (ha : 0 < w a) (hfin : S13.atomicLaw w univ < ∞) :
    0 < S13.normalizeOr cemetery (S13.atomicLaw w) {a} := by
  have he : S13.atomicLaw w {a} = w a := Measure.sum_smul_dirac_singleton
  have ht : 0 < S13.atomicLaw w univ := ha.trans_le (he ▸ measure_mono (subset_univ _))
  rw [S13.normalizeOr, if_neg (not_or.mpr ⟨ht.ne', hfin.ne⟩), Measure.smul_apply,
    smul_eq_mul, he]
  exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr hfin.ne) ha.ne'

theorem completedReference_atom (c : FiniteChartCode) (P : ℝ) (k : RawChartKey c) :
    completedReferenceLaw c P {k} =
      nuisanceLaw c P k.1 {k.2} * ∏ b, referenceBlockLaw c b P {k.1 b} := by
  haveI : ∀ b, IsProbabilityMeasure (referenceBlockLaw c b P) :=
    fun b => I01.D7_14_actual_of S13.reference_probability c b P
  haveI := nuisanceKernel_markov c P
  have hs : ({k} : Set (RawChartKey c)) = {k.1} ×ˢ {k.2} := by
    ext z
    simp [Prod.ext_iff]
  rw [completedReferenceLaw, hs, Measure.compProd_apply_prod
    (measurableSet_singleton _) (measurableSet_singleton _), lintegral_singleton,
    S13.kernelOrZero_apply _ (measurable_of_countable _), Measure.pi_singleton]

theorem completedReference_atom_pos (c : FiniteChartCode) (P : ℝ)
    (k : RawChartKey c)
    (hb : ∀ b, 0 < referenceBlockLaw c b P {k.1 b})
    (hn : 0 < nuisanceMass c P k.1 k.2)
    (hf : S13.atomicLaw (nuisanceMass c P k.1) univ < ∞) :
    0 < completedReferenceLaw c P {k} := by
  rw [completedReference_atom]
  exact ENNReal.mul_pos (normalized_atom_pos _ _ _ hn hf).ne'
    (Finset.prod_ne_zero_iff.mpr fun b _ => (hb b).ne')

end CriticalFK.P562
