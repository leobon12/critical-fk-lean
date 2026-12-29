import CriticalFK.P493ExceptionalCover
import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving

/-! The two-sided exceptional-set construction only needs null measurable sections. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P493
variable {O X : Type*} [MeasurableSpace O] [MeasurableSpace X]

theorem countableBad_congr (ρ : Measure O) (μ : Measure X)
    {B R : ℕ → Set (O × X)} (h : ∀ n, B n =ᵐ[ρ.prod μ] R n)
    (Q : Measure ((O × X) × ℕ)) (hQ : Q.map Prod.fst = ρ.prod μ) :
    Q (countableBad B) = Q (countableBad R) := by
  have hq : Measure.QuasiMeasurePreserving Prod.fst Q (ρ.prod μ) :=
    ⟨measurable_fst, by rw [hQ]⟩
  apply measure_congr
  have he : ∀ᵐ z ∂ρ.prod μ, ∀ n, (z ∈ B n) = (z ∈ R n) := ae_all_iff.mpr h
  filter_upwards [hq.ae he] with z hz
  exact hz z.2

theorem null_exceptional_cover (ρ : Measure O) [IsProbabilityMeasure ρ]
    (μ : Measure X) [IsProbabilityMeasure μ]
    {R : ℕ → Set (O × X)} (hR : ∀ n, NullMeasurableSet (R n) (ρ.prod μ))
    {p : ℕ → O → ℝ≥0∞} (hp : ∀ n, Measurable (p n))
    (hs : ∀ o, ∑' n, p n o = 1) {η : ℝ≥0∞}
    (hbad : ∀ Q : Measure ((O × X) × ℕ), IsProbabilityMeasure Q →
      Q.map Prod.fst = ρ.prod μ →
      Q.map (fun z => (z.1.1, z.2)) = countableDensityLaw ρ p →
      Q (countableBad R) ≤ η) :
    ∃ U : Set (O × X), ∃ W : Set (O × ℕ),
      MeasurableSet U ∧ MeasurableSet W ∧
      (ρ.prod μ) U ≤ 2 * η ∧ countableDensityLaw ρ p W ≤ 2 * η ∧
      ∀ o x n, (o, x) ∈ R n → (o, x) ∈ U ∨ (o, n) ∈ W := by
  let B := fun n => toMeasurable (ρ.prod μ) (R n)
  have hB (n : ℕ) : MeasurableSet (B n) := measurableSet_toMeasurable _ _
  obtain ⟨Q, hQ, hrow, hcol, U, W, hU, hW, hUm, hWm, hcover⟩ :=
    measurable_exceptional_cover ρ μ hB hp hs
  have he := countableBad_congr ρ μ (fun n => (hR n).toMeasurable_ae_eq) Q hrow
  have hsmall : Q (countableBad B) ≤ η := he.trans_le (hbad Q hQ hrow hcol)
  have hsmall' : 2 * Q (countableBad B) ≤ 2 * η :=
    mul_le_mul le_rfl hsmall bot_le bot_le
  exact ⟨U, W, hU, hW, hUm.trans hsmall', hWm.trans hsmall',
    fun o x n h => hcover o x n (subset_toMeasurable _ _ h)⟩

#print axioms null_exceptional_cover
end CriticalFK.P493
