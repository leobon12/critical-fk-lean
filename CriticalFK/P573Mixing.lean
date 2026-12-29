import CriticalFK.P573Local

/-! Countable mixtures and atomwise kernel calculations for the helper prior. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal
namespace CriticalFK.P573
open I01

def mixAt {d : ℕ} (p : ℕ) (t : Fin d → ℤ) (u : ℕ) (h : S20.HelperHistory)
    (f : FiniteBalancedSample → S20.HelperHistory → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' z, ∑' η, if decorateHistory z t u η = h then finiteBalancedLaw p {z} * f z η else 0

theorem mixAt_congr {d p u : ℕ} {t : Fin d → ℤ} {h : S20.HelperHistory}
    {f g : FiniteBalancedSample → S20.HelperHistory → ℝ≥0∞}
    (he : ∀ z η, decorateHistory z t u η = h → f z η = g z η) :
    mixAt p t u h f = mixAt p t u h g := by
  unfold mixAt
  refine tsum_congr fun z => tsum_congr fun η => ?_
  split_ifs with hh
  · rw [he z η hh]
  · rfl

theorem mixAt_mono {d p u : ℕ} {t : Fin d → ℤ} {h : S20.HelperHistory}
    {f g : FiniteBalancedSample → S20.HelperHistory → ℝ≥0∞}
    (he : ∀ z η, decorateHistory z t u η = h → f z η ≤ g z η) :
    mixAt p t u h f ≤ mixAt p t u h g := by
  unfold mixAt
  refine ENNReal.tsum_le_tsum fun z => ENNReal.tsum_le_tsum fun η => ?_
  split_ifs with hh
  · exact mul_le_mul_right (he z η hh) _
  · exact le_rfl

theorem mixAt_mul {d : ℕ} (p : ℕ) (t : Fin d → ℤ) (u : ℕ) (h : S20.HelperHistory)
    (f : FiniteBalancedSample → S20.HelperHistory → ℝ≥0∞) (a : ℝ≥0∞) :
    mixAt p t u h (fun z η => f z η * a) = mixAt p t u h f * a := by
  unfold mixAt
  rw [← ENNReal.tsum_mul_right]
  refine tsum_congr fun z => ?_
  rw [← ENNReal.tsum_mul_right]
  refine tsum_congr fun η => ?_
  split_ifs <;> simp [mul_assoc]

theorem compProd_atom {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSingletonClass A] [MeasurableSingletonClass B]
    (μ : Measure A) [SFinite μ] (κ : Kernel A B) [IsSFiniteKernel κ] (a : A) (b : B) :
    (μ ⊗ₘ κ) {(a,b)} = μ {a} * κ a {b} := by
  rw [← singleton_prod_singleton, Measure.compProd_apply_prod
    (measurableSet_singleton _) (measurableSet_singleton _), lintegral_singleton]
  exact mul_comm _ _

theorem measure_le_of_atoms {A : Type*} [Countable A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {μ ν : Measure A} (h : ∀ a, μ {a} ≤ ν {a}) : μ ≤ ν := by
  refine Measure.le_iff'.2 fun s => ?_
  rw [← Measure.tsum_indicator_apply_singleton μ s s.to_countable.measurableSet,
    ← Measure.tsum_indicator_apply_singleton ν s s.to_countable.measurableSet]
  exact ENNReal.tsum_le_tsum fun a => by
    by_cases ha : a ∈ s <;> simp [ha, h a]

theorem restrict_atom {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    (μ : Measure A) (s : Set A) (a : A) :
    (μ.restrict s) {a} = if a ∈ s then μ {a} else 0 := by
  rw [Measure.restrict_apply (measurableSet_singleton _)]
  by_cases ha : a ∈ s
  · simp [ha, singleton_inter_of_mem ha]
  · simp [ha, singleton_inter_eq_empty.mpr ha]

instance unused_markov : IsMarkovKernel S20.unusedFillingKernel :=
  ⟨fun h => (P397.HelperKernelFacts_of.1 h).2⟩

instance raw_markov : IsMarkovKernel S20.helperRawKernel :=
  ⟨fun h => (P397.HelperKernelFacts_of.2 h).2⟩

end CriticalFK.P573
