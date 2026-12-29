import CriticalFK.P05Ballot
import Mathlib.Probability.Independence.Integration

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open MinkowskiContent.Killed
open scoped NNReal ENNReal

namespace CriticalFK.P05

def stopPath (t : ℝ≥0) (f : C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) :=
  ⟨fun u => f (min u t), by fun_prop⟩

lemma measurable_stopPath (t : ℝ≥0) : Measurable (stopPath t) :=
  ContinuousMap.measurable_iff_eval.2 fun u => ContinuousMap.measurable_eval _

def killedWeight (L : ℝ) (t : ℝ≥0) (f : C(ℝ≥0, ℝ)) : ℝ≥0∞ :=
  (survSet L 2 t).indicator
    (fun f => ENNReal.ofReal (Real.exp (-(3 * (L + 2 * t + f t))))) f

lemma measurable_killedWeight (L : ℝ) (t : ℝ≥0) : Measurable (killedWeight L t) := by
  apply Measurable.indicator _ (measurableSet_survSet _ _ _)
  exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
    (((measurable_const.add (ContinuousMap.measurable_eval t)).const_mul 3).neg))

lemma killedWeight_stopPath (L : ℝ) (t : ℝ≥0) (f : C(ℝ≥0, ℝ)) :
    killedWeight L t (stopPath t f) = killedWeight L t f := by
  have he : stopPath t f ∈ survSet L 2 t ↔ f ∈ survSet L 2 t := by
    simp only [survSet, mem_ofPred_eq, stopPath, ContinuousMap.coe_mk]
    constructor <;> intro h u hu <;> simpa only [min_eq_left hu] using h u hu
  unfold killedWeight
  by_cases hf : f ∈ survSet L 2 t
  · rw [indicator_of_mem (he.2 hf), indicator_of_mem hf]
    simp [stopPath]
  · rw [indicator_of_notMem (mt he.1 hf), indicator_of_notMem hf]

/-- A cell tail after an independent fine fluctuation is added to a Brownian
endpoint whose preceding path is below a barrier. -/
theorem ballot_independent_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : Ω → C(ℝ≥0, ℝ)} (hB : Measurable B)
    (hlaw : P.map B = BouRabeeGwynne.realWienerLaw)
    {V : Ω → ℝ} (hV : Measurable V) {C : ℝ} (hC : 0 ≤ C)
    (hM : ∫⁻ ω, ENNReal.ofReal (Real.exp (3 * V ω)) ∂P ≤ ENNReal.ofReal C)
    {L : ℝ} (hL : 0 ≤ L) {t : ℝ≥0} (ht : 0 < t) (a : ℝ)
    (hi : IndepFun V (fun ω => stopPath t (B ω)) P) :
    P {ω | (∀ u ≤ t, 0 < L + 2 * u + B ω u) ∧
      a ≤ -B ω t + V ω - 2 * t} ≤
      ENNReal.ofReal (C * Real.exp (L - 3 * a - 2 * t) *
        (Real.sqrt (2 * Real.pi * t))⁻¹ * (2 * L / t)) := by
  let A := {ω | ∀ u ≤ t, 0 < L + 2 * u + B ω u}
  let E := {ω | (∀ u ≤ t, 0 < L + 2 * u + B ω u) ∧
      a ≤ -B ω t + V ω - 2 * t}
  let U := fun ω => ENNReal.ofReal (Real.exp (3 * V ω))
  let W := fun ω => killedWeight L t (B ω)
  have hAm : MeasurableSet A := hB (measurableSet_survSet _ _ _)
  have hEm : MeasurableSet E := hAm.inter (measurableSet_le measurable_const
    ((((ContinuousMap.measurable_eval t).comp hB).neg.add hV).sub_const _))
  have hUm : Measurable U := by dsimp [U]; fun_prop
  have hWm : Measurable W := (measurable_killedWeight L t).comp hB
  have hUW : IndepFun U W P := by
    have hi' := hi.comp
      (show Measurable (fun v : ℝ => ENNReal.ofReal (Real.exp (3 * v))) by fun_prop)
      (measurable_killedWeight L t)
    simpa only [Function.comp_def, killedWeight_stopPath] using hi'
  have hdom : ∀ ω, E.indicator (1 : Ω → ℝ≥0∞) ω ≤
      ENNReal.ofReal (Real.exp (3 * (L - a))) * (U ω * W ω) := by
    intro ω
    by_cases hω : ω ∈ E
    · rw [indicator_of_mem hω]
      change 1 ≤ ENNReal.ofReal (Real.exp (3 * (L - a))) *
        (ENNReal.ofReal (Real.exp (3 * V ω)) * killedWeight L t (B ω))
      rw [killedWeight, indicator_of_mem (show B ω ∈ survSet L 2 t from hω.1),
        ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← Real.exp_add, ← Real.exp_add]
      apply ENNReal.one_le_ofReal.2
      apply Real.one_le_exp_iff.2
      have := hω.2
      linarith
    · rw [indicator_of_notMem hω]
      exact zero_le
  have hWbound : ∫⁻ ω, W ω ∂P ≤ ENNReal.ofReal
      (Real.exp (-2 * L - 2 * t) * (Real.sqrt (2 * Real.pi * t))⁻¹ * (2 * L / t)) := by
    change ∫⁻ ω, A.indicator (fun ω => ENNReal.ofReal
      (Real.exp (-(3 * (L + 2 * t + B ω t))))) ω ∂P ≤ _
    rw [lintegral_indicator hAm]
    exact ballot_exp_moment hB hlaw hL ht
  calc
    P E = ∫⁻ ω, E.indicator (1 : Ω → ℝ≥0∞) ω ∂P := (lintegral_indicator_one hEm).symm
    _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (3 * (L - a))) * (U ω * W ω) ∂P :=
      lintegral_mono hdom
    _ = ENNReal.ofReal (Real.exp (3 * (L - a))) *
        ((∫⁻ ω, U ω ∂P) * ∫⁻ ω, W ω ∂P) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun'' hUm.aemeasurable hWm.aemeasurable hUW]
    _ ≤ ENNReal.ofReal (Real.exp (3 * (L - a))) *
        (ENNReal.ofReal C * ENNReal.ofReal
          (Real.exp (-2 * L - 2 * t) * (Real.sqrt (2 * Real.pi * t))⁻¹ * (2 * L / t))) := by
      gcongr
    _ = _ := by
      rw [← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      congr 1
      calc
        _ = C * (Real.exp (3 * (L - a)) * Real.exp (-2 * L - 2 * t)) *
            (Real.sqrt (2 * Real.pi * t))⁻¹ * (2 * L / t) := by ring
        _ = _ := by rw [← Real.exp_add]; ring_nf

end CriticalFK.P05
