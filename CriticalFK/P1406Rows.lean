import CriticalFK.P1406Fibre
import CriticalFK.P1298Scaled

/-! The rows of the independent reference blocks are of order P, up to small probability. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1406
open I01

theorem reference_two {A O D : Type} [MeasurableSpace A] [MeasurableSpace O]
    [MeasurableSpace D] [Countable A] [Countable O] [MeasurableSingletonClass A]
    [MeasurableSingletonClass O] (r : S13.ReferenceRecipe A O D) (P : ℝ) (G : Set A) (T : Set O)
    (κ : ℝ≥0∞) (h : ∀ a ∈ G, S13.completionLaw r P a T ≤ κ) :
    S13.referenceExperiment r P {z | z.1.2 ∈ T} ≤ S13.firstLaw r P Gᶜ + κ := by
  have : IsProbabilityMeasure (S13.firstLaw r P) := S13.normalizeOr_probability _ _
  have := S13.kernelOrZero_markov (S13.completionLaw r P) (measurable_of_countable _)
    (fun _ => S13.normalizeOr_probability _ _)
  have := S13.kernelOrZero_markov (fun z : A × O => S13.terminalLaw r z.2)
    (measurable_of_countable _) (fun _ => S13.normalizeOr_probability _ _)
  have hm : MeasurableSet {z : A × O | z.2 ∈ T} := (Set.to_countable _).measurableSet
  have h1 : S13.referenceExperiment r P {z | z.1.2 ∈ T} =
      (S13.referenceExperiment r P).fst {z : A × O | z.2 ∈ T} := by
    rw [Measure.fst_apply hm]; rfl
  rw [h1, S13.referenceExperiment, Measure.fst_compProd, Measure.compProd_apply hm]
  have h2 : ∫⁻ a, (Gᶜ.indicator (fun _ => (1 : ℝ≥0∞)) a + κ) ∂S13.firstLaw r P =
      S13.firstLaw r P Gᶜ + κ := by
    rw [lintegral_add_right _ measurable_const,
      lintegral_indicator_const (Set.to_countable _).measurableSet, one_mul, lintegral_const,
      measure_univ, mul_one]
  rw [← h2]
  refine lintegral_mono fun a => ?_
  rw [S13.kernelOrZero_apply _ (measurable_of_countable _)]
  by_cases ha : a ∈ G
  · exact (h a ha).trans le_add_self
  · have : IsProbabilityMeasure (S13.completionLaw r P a) := S13.normalizeOr_probability _ _
    rw [indicator_of_mem (show a ∈ Gᶜ from ha)]
    exact prob_le_one.trans le_self_add

theorem rows_tight (c : FiniteChartCode) (hc : c.Separable) (ε : ℝ) (hε : 0 < ε) :
    ∃ B P₀ : ℝ, ∀ P ≥ P₀, 1 < P → (Measure.pi fun b => referenceBlockLaw c b P)
      {a | ∃ b i, B < |P1298.rowsOf c P a b i|} ≤ ENNReal.ofReal ε := by
  let N : ℝ := (Fintype.card (Fin c.blocks) : ℝ)
  let η : ℝ := ε / (2 * (N + 1))
  have hη : 0 < η := by positivity
  choose B₁ P₁ hB₁ h1 using fun b => first_tame c b η hη
  choose B hB h2 using fun b => fibre_tail c b hc (B₁ b) (by linarith [hB₁ b]) η hη
  refine ⟨∑ b, B b, ∑ b, |P₁ b|, fun P hP hP1 => ?_⟩
  have hP0 : 0 < P := by linarith
  have := fun b => P1298.blockLaw_probability c b P
  let E (b : Fin c.blocks) : Set (BlockAtom c b) := {z | ∃ i, B b * P < |(z.1.2 i : ℝ)|}
  have hE : ∀ b, referenceBlockLaw c b P (E b) ≤ ENNReal.ofReal (2 * η) := by
    intro b
    have hb : P₁ b ≤ P := (le_abs_self _).trans ((Finset.single_le_sum
      (f := fun b => |P₁ b|) (fun _ _ => abs_nonneg _) (Finset.mem_univ b)).trans hP)
    refine (reference_two (chartReferenceRecipe c b) P (tame c b (B₁ b) P)
      {o | ∃ i, B b * P < |(o i : ℝ)|} _ (h2 b P hP1)).trans ?_
    rw [two_mul, ENNReal.ofReal_add hη.le hη.le]
    exact add_le_add (h1 b P hb hP1) le_rfl
  have hsub : {a : BlockAtoms c | ∃ b i, ∑ b, B b < |P1298.rowsOf c P a b i|} ⊆
      ⋃ b, Function.eval b ⁻¹' E b := by
    rintro a ⟨b, i, h⟩
    refine mem_iUnion.2 ⟨b, i, ?_⟩
    have h3 : B b < |P1298.rowsOf c P a b i| :=
      (Finset.single_le_sum (fun b _ => hB b) (Finset.mem_univ b)).trans_lt h
    rw [P1298.rowsOf, abs_div, abs_of_pos hP0, lt_div_iff₀ hP0] at h3
    exact h3
  refine (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans
    ((Finset.sum_le_sum (g := fun _ => ENNReal.ofReal (2 * η)) fun b _ => ?_).trans ?_))
  · rw [(measurePreserving_eval (fun b => referenceBlockLaw c b P) b).measure_preimage
      (Set.to_countable _).measurableSet.nullMeasurableSet]
    exact hE b
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : N * (2 * η) = N / (N + 1) * ε := by simp only [η]; field_simp
    change N * (2 * η) ≤ ε
    rw [e]
    exact mul_le_of_le_one_left hε.le ((div_le_one (by positivity)).2 (by linarith))

end CriticalFK.P1406
