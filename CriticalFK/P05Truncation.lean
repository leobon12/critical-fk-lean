import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

noncomputable section
open MeasureTheory Set MeasureTheory.Measure
open scoped ENNReal NNReal

namespace CriticalFK.P05

variable {G Ω : Type*} [MeasurableSpace G] [MeasurableSpace Ω]

/-- Truncate by the total mass of the entire space. -/
def truncateMass (R : ℝ≥0) (μ : Measure G) : Measure G :=
  if μ univ ≤ (R : ℝ≥0∞) then μ else 0

lemma measurable_truncateMass (R : ℝ≥0) : Measurable (truncateMass (G := G) R) := by
  classical
  exact measurable_id.ite (measurableSet_le (Measure.measurable_coe MeasurableSet.univ) measurable_const)
    measurable_const

lemma truncateMass_univ_le (R : ℝ≥0) (μ : Measure G) :
    truncateMass R μ univ ≤ (R : ℝ≥0∞) := by
  classical
  unfold truncateMass
  split_ifs with h
  · exact h
  · simp

def truncatedExpectation (P : Measure Ω) (V : Ω → Measure G) (R : ℝ≥0) : Measure G :=
  P.bind (fun ω => truncateMass R (V ω))

lemma truncatedExpectation_apply {P : Measure Ω} {V : Ω → Measure G}
    (hV : Measurable V) (R : ℝ≥0) {B : Set G} (hB : MeasurableSet B) :
    truncatedExpectation P V R B = ∫⁻ ω, truncateMass R (V ω) B ∂P :=
  Measure.bind_apply hB ((measurable_truncateMass R).comp hV).aemeasurable

lemma truncatedExpectation_univ_le {P : Measure Ω} [IsProbabilityMeasure P]
    {V : Ω → Measure G} (hV : Measurable V) (R : ℝ≥0) :
    truncatedExpectation P V R univ ≤ (R : ℝ≥0∞) := by
  rw [truncatedExpectation_apply hV R MeasurableSet.univ]
  calc
    _ ≤ ∫⁻ _ : Ω, (R : ℝ≥0∞) ∂P := lintegral_mono fun ω => truncateMass_univ_le R (V ω)
    _ = _ := by simp

lemma truncatedExpectation_finite {P : Measure Ω} [IsProbabilityMeasure P]
    {V : Ω → Measure G} (hV : Measurable V) (R : ℝ≥0) :
    IsFiniteMeasure (truncatedExpectation P V R) :=
  ⟨(truncatedExpectation_univ_le hV R).trans_lt (ENNReal.coe_lt_top)⟩

lemma truncateMass_map {f : G → G} (hf : Measurable f) (R : ℝ≥0) (μ : Measure G) :
    truncateMass R (μ.map f) = (truncateMass R μ).map f := by
  classical
  have ht : μ.map f univ = μ univ := by rw [Measure.map_apply hf MeasurableSet.univ]; simp
  simp only [truncateMass, ht]
  split_ifs <;> simp

variable [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [BorelSpace G]

lemma truncatedExpectation_invariant {P : Measure Ω} [IsProbabilityMeasure P]
    {V : Ω → Measure G} (hV : Measurable V)
    (hstat : ∀ t, P.map (fun ω => (V ω).map (fun x => t + x)) = P.map V)
    (R : ℝ≥0) : IsAddLeftInvariant (truncatedExpectation P V R) := by
  constructor
  intro t
  have ht : Measurable (fun x : G => t + x) := (continuous_const.add continuous_id).measurable
  have hMV := (Measure.measurable_map _ ht).comp hV
  ext B hB
  rw [Measure.map_apply ht hB, truncatedExpectation_apply hV R (ht hB),
    truncatedExpectation_apply hV R hB]
  let f : Measure G → ℝ≥0∞ := fun μ => truncateMass R μ B
  have hf : Measurable f := (Measure.measurable_coe hB).comp (measurable_truncateMass R)
  calc
    _ = ∫⁻ ω, f ((V ω).map (fun x => t + x)) ∂P := by
      apply lintegral_congr
      intro ω
      dsimp [f]
      rw [truncateMass_map ht, Measure.map_apply ht hB]
    _ = ∫⁻ μ, f μ ∂P.map (fun ω => (V ω).map (fun x => t + x)) :=
      (lintegral_map hf hMV).symm
    _ = ∫⁻ μ, f μ ∂P.map V := by rw [hstat t]
    _ = _ := lintegral_map hf hV

variable [CompactSpace G]

/-- The bounded expected measure has constant density with respect to Haar area. -/
theorem truncatedExpectation_le_haar
    (mH : Measure G) [IsAddHaarMeasure mH] [IsProbabilityMeasure mH]
    {P : Measure Ω} [IsProbabilityMeasure P] {V : Ω → Measure G}
    (hV : Measurable V)
    (hstat : ∀ t, P.map (fun ω => (V ω).map (fun x => t + x)) = P.map V)
    (R : ℝ≥0) (B : Set G) :
    truncatedExpectation P V R B ≤ (R : ℝ≥0∞) * mH B := by
  let ν := truncatedExpectation P V R
  let : IsFiniteMeasure ν := truncatedExpectation_finite hV R
  let : IsAddLeftInvariant ν := truncatedExpectation_invariant hV hstat R
  have he := Measure.isAddInvariant_eq_smul_of_compactSpace ν mH
  have hm := congrArg (fun m : Measure G => m univ) he
  simp only [Measure.smul_apply, measure_univ, ENNReal.smul_def, smul_eq_mul, mul_one] at hm
  change ν B ≤ _
  rw [he, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, ← hm]
  exact mul_le_mul' (truncatedExpectation_univ_le hV R) le_rfl

/-- A quantitative small-set estimate, with no first-moment assumption. -/
theorem stationary_small_set_bound
    (mH : Measure G) [IsAddHaarMeasure mH] [IsProbabilityMeasure mH]
    {P : Measure Ω} [IsProbabilityMeasure P] {V : Ω → Measure G}
    (hV : Measurable V)
    (hstat : ∀ t, P.map (fun ω => (V ω).map (fun x => t + x)) = P.map V)
    (R : ℝ≥0) {a : ℝ≥0} (ha : 0 < a) {B : Set G} (hB : MeasurableSet B) :
    P {ω | (a : ℝ≥0∞) < V ω B} ≤
      P {ω | (R : ℝ≥0∞) < V ω univ} + (R : ℝ≥0∞) * mH B / a := by
  let f : Ω → ℝ≥0∞ := fun ω => truncateMass R (V ω) B
  have hf : Measurable f :=
    (Measure.measurable_coe hB).comp ((measurable_truncateMass R).comp hV)
  have hsub : {ω | (a : ℝ≥0∞) < V ω B} ⊆
      {ω | (R : ℝ≥0∞) < V ω univ} ∪ {ω | (a : ℝ≥0∞) ≤ f ω} := by
    intro ω hω
    by_cases h : V ω univ ≤ (R : ℝ≥0∞)
    · right
      simpa [f, truncateMass, h] using hω.le
    · exact Or.inl (lt_of_not_ge h)
  have ha0 : (a : ℝ≥0∞) ≠ 0 := by exact_mod_cast ha.ne'
  have hm := meas_ge_le_lintegral_div (μ := P) hf.aemeasurable ha0 (ENNReal.coe_ne_top (r := a))
  have hi : (∫⁻ ω, f ω ∂P) ≤ (R : ℝ≥0∞) * mH B := by
    rw [← truncatedExpectation_apply hV R hB]
    exact truncatedExpectation_le_haar mH hV hstat R B
  have hm' : P {ω | (a : ℝ≥0∞) ≤ f ω} ≤ (R : ℝ≥0∞) * mH B / a :=
    hm.trans (by gcongr)
  exact (measure_mono hsub).trans
    ((measure_union_le _ _).trans (add_le_add le_rfl hm'))

end CriticalFK.P05
