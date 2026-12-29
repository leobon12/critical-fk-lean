import CriticalFK.P562Probability

noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P562
open I01

theorem atomicLaw_withDensity {A : Type*} [MeasurableSpace A]
    [MeasurableSingletonClass A] (r w : A → ℝ≥0∞) :
    (S13.atomicLaw r).withDensity w = S13.atomicLaw (fun a => w a * r a) := by
  simp only [S13.atomicLaw, withDensity_sum, withDensity_smul_measure,
    dirac_withDensity, smul_smul, mul_comm]

theorem chartLedger_weight {Ω : Type} [MeasurableSpace Ω]
    (p : PrimaryData Ω) (c : FiniteChartCode) (bound j : ℕ) (k : RawChartKey c) :
    (chartLedger p c bound j).enumeratedWeight k =
      if ∃ x m, c.Realized x (p.scale j) m ∧ rawChartKey c x (p.scale j) m = k
      then (chartLedger p c bound j).actualMass k /
        (chartLedger p c bound j).referenceMass k else 0 := by
  have h : (∀ _ : S13.AssemblyConstraint,
      ∃ x m, c.Realized x (p.scale j) m ∧ rawChartKey c x (p.scale j) m = k) ↔
      (∃ x m, c.Realized x (p.scale j) m ∧ rawChartKey c x (p.scale j) m = k) :=
    ⟨fun h => h .residueClass, fun h _ => h⟩
  simp only [S13.DensityLedger.enumeratedWeight, chartLedger, h,
    Finset.prod_ite_eq', Finset.mem_univ, ite_true]

/-- A positive atom of a restricted law has a realized witness as soon as
its level set is measurable. This does not require measurability of the cut. -/
theorem chartLedger_allowed {Ω : Type} [MeasurableSpace Ω]
    (p : PrimaryData Ω) (c : FiniteChartCode) (bound j : ℕ)
    (hm : Measurable (finiteKey p c j)) (k : RawChartKey c)
    (hk : (chartLedger p c bound j).actualMass k ≠ 0) :
    ∃ x m, c.Realized x (p.scale j) m ∧ rawChartKey c x (p.scale j) m = k := by
  have hs : MeasurableSet {z | finiteKey p c j z = k} :=
    hm (measurableSet_singleton k)
  change (p.law.prod mosaicMarkLaw).restrict (finiteChartEvent p c bound j)
    {z | finiteKey p c j z = k} ≠ 0 at hk
  rw [Measure.restrict_apply hs] at hk
  obtain ⟨z, hz⟩ := nonempty_of_measure_ne_zero hk
  exact ⟨p.finite j z.1, z.2, hz.2.2, hz.1⟩

theorem chartLedger_allowed_of_cut {Ω : Type} [MeasurableSpace Ω]
    (p : PrimaryData Ω) (c : FiniteChartCode) (bound j : ℕ)
    (hm : NullMeasurableSet (finiteChartEvent p c bound j) (p.law.prod mosaicMarkLaw))
    (k : RawChartKey c) (hk : (chartLedger p c bound j).actualMass k ≠ 0) :
    ∃ x m, c.Realized x (p.scale j) m ∧ rawChartKey c x (p.scale j) m = k := by
  change (p.law.prod mosaicMarkLaw).restrict (finiteChartEvent p c bound j)
    {z | finiteKey p c j z = k} ≠ 0 at hk
  rw [Measure.restrict_apply₀' hm] at hk
  obtain ⟨z, hz⟩ := nonempty_of_measure_ne_zero hk
  exact ⟨p.finite j z.1, z.2, hz.2.2, hz.1⟩

/-- Once the support inclusion is established, the exact quotient and its
measure identity follow without a separate finite-weight calculation. -/
theorem chartLedger_density {Ω : Type} [MeasurableSpace Ω]
    (p : PrimaryData Ω) (c : FiniteChartCode) (bound j : ℕ)
    (ha : ∀ k, (chartLedger p c bound j).actualMass k ≠ 0 →
      ∃ x m, c.Realized x (p.scale j) m ∧ rawChartKey c x (p.scale j) m = k)
    (hs : ∀ k, (chartLedger p c bound j).actualMass k ≠ 0 →
      0 < (chartLedger p c bound j).referenceMass k ∧
        (chartLedger p c bound j).referenceMass k < ∞) :
    S13.U7_4_density_atoms (chartLedger p c bound j) := by
  have he : ∀ k, (chartLedger p c bound j).actualMass k =
      (chartLedger p c bound j).enumeratedWeight k *
        (chartLedger p c bound j).referenceMass k := by
    intro k
    rw [chartLedger_weight]
    by_cases hk : (chartLedger p c bound j).actualMass k = 0
    · simp [hk]
    · rw [if_pos (ha k hk)]
      exact (ENNReal.div_mul_cancel (hs k hk).1.ne' (hs k hk).2.ne).symm
  refine ⟨hs, he, ?_⟩
  rw [atomicLaw_withDensity]
  congr 1
  exact funext he

end CriticalFK.P562
