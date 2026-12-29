import CriticalFK.P38LargeChildFunctions

/-! Applying the crossing bound twice gives a squared-area estimate for
the number of children whose next layer has a large cell. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal Classical

namespace CriticalFK.P38
open S10

def childSumFunction (f : (V : Window) → ℝ → Fld V → ℝ≥0∞)
    (U : Window) (c : ℝ) (k : Fld U) : ℝ≥0∞ :=
  ∑' i : ℕ, nodeFunction f [i] U c k

theorem measurableLocal_childSumFunction (hF : TwoValuedFamilySpec twoValuedFamily)
    {f : (V : Window) → ℝ → Fld V → ℝ≥0∞} (hf : MeasurableLocalFunction f) :
    MeasurableLocalFunction (childSumFunction f) := by
  intro W
  convert Measurable.ennreal_tsum (fun i => measurable_nodeFunction hF hf [i] W) using 1
  funext p
  by_cases hp : p.1 ≤ W
  · simp only [ite_eq_left hp, childSumFunction]
  · simp only [ite_eq_right hp, tsum_zero]

theorem nodeFunction_mul (q : ℝ≥0∞) (f : (V : Window) → ℝ → Fld V → ℝ≥0∞)
    (s : List ℕ) (U : Window) (c : ℝ) (k : Fld U) :
    nodeFunction (fun V d l => q * f V d l) s U c k = q * nodeFunction f s U c k := by
  unfold nodeFunction
  split_ifs <;> simp

theorem childSumFunction_mul (q : ℝ≥0∞) (f : (V : Window) → ℝ → Fld V → ℝ≥0∞)
    (U : Window) (c : ℝ) (k : Fld U) :
    childSumFunction (fun V d l => q * f V d l) U c k = q * childSumFunction f U c k := by
  simp only [childSumFunction, nodeFunction_mul, ENNReal.tsum_mul_left]

theorem childSum_expectation_le (hF : TwoValuedFamilySpec twoValuedFamily)
    {B U : Window} (hU : P25.BoundedDisk U) (hUB : U ≤ B)
    {f g : (V : Window) → ℝ → Fld V → ℝ≥0∞}
    (hf : MeasurableLocalFunction f) (hg : MeasurableLocalFunction g)
    (hb : ∀ V : Window, P25.BoundedDisk V → V ≤ B → ∀ c : ℝ,
      (∫⁻ k, f V c k ∂gffLaw V (fun _ => c)) ≤ ∫⁻ k, g V c k ∂gffLaw V (fun _ => c))
    (c : ℝ) :
    (∫⁻ k, childSumFunction f U c k ∂gffLaw U (fun _ => c)) ≤
      ∫⁻ k, childSumFunction g U c k ∂gffLaw U (fun _ => c) := by
  unfold childSumFunction
  rw [lintegral_tsum (fun i => (measurable_localFunction_at
      (measurable_nodeFunction hF hf [i]) U c).aemeasurable),
    lintegral_tsum (fun i => (measurable_localFunction_at
      (measurable_nodeFunction hF hg [i]) U c).aemeasurable)]
  exact ENNReal.tsum_le_tsum fun i => nodeFunction_expectation_le hF hf hg hb [i] U hU hUB c

theorem tsum_cell_volume_le (U : Window) (A : Layer) :
    (∑' i, volume (points (cell U A i))) ≤ volume (points U) := by
  rw [← measure_iUnion (fun _ _ h => cells_disjoint U A h)
    (fun i => (cell U A i).isOpen.measurableSet)]
  exact measure_mono (iUnion_subset fun i => cell_subset U A i)

theorem childSum_wideArea_le (U : Window) (c r : ℝ) (k : Fld U) :
    childSumFunction (wideAreaFunction r) U c k ≤
      volume (points U) * largeChildFunction r U c k := by
  by_cases hl : LargeChild U (rootLayer U c k) r
  · simp only [largeChildFunction, ite_eq_left hl, mul_one]
    apply le_trans (ENNReal.tsum_le_tsum (g := fun i =>
      volume (points (cell U (rootLayer U c k) i))) _) (tsum_cell_volume_le U _)
    intro i
    simp only [nodeFunction, wideAreaFunction, wideArea, nodeState_singleton]
    split_ifs <;> simp
  · have hz (i : ℕ) : ¬ r < Metric.diam (points (cell U (rootLayer U c k) i)) :=
      fun hi => hl ⟨i, hi⟩
    simp only [childSumFunction, nodeFunction, nodeState_singleton, wideAreaFunction,
      wideArea, ite_eq_right (hz _), ite_self, tsum_zero, largeChildFunction,
      ite_eq_right hl, mul_zero, le_refl]

def grandchildAlarm (r : ℝ) := childSumFunction (largeChildFunction r)

theorem grandchild_expectation_le (hF : TwoValuedFamilySpec twoValuedFamily)
    (r : ℝ) (K : ℝ≥0∞)
    (hb : ∀ V : Window, P25.BoundedDisk V → ∀ c : ℝ,
      (gffLaw V (fun _ => c)) {k | LargeChild V (rootLayer V c k) r} ≤
        K * volume (points V))
    {U : Window} (hU : P25.BoundedDisk U) (c : ℝ) :
    (∫⁻ k, grandchildAlarm r U c k ∂gffLaw U (fun _ => c)) ≤
      K ^ 2 * volume (points U) ^ 2 := by
  have hf := measurableLocal_largeChildFunction hF r
  have hw := measurableLocal_wideAreaFunction r
  calc
    _ ≤ ∫⁻ k, childSumFunction (fun V d l => K * wideAreaFunction r V d l) U c k
        ∂gffLaw U (fun _ => c) :=
      childSum_expectation_le hF hU le_rfl hf (measurableLocalFunction_mul hw K)
        (fun V hV _ d => largeChild_expectation_le_wide hF hV d r K (hb V hV d)) c
    _ = K * ∫⁻ k, childSumFunction (wideAreaFunction r) U c k ∂gffLaw U (fun _ => c) := by
      simp_rw [childSumFunction_mul]
      exact lintegral_const_mul K (measurable_localFunction_at
        (measurableLocal_childSumFunction hF hw) U c)
    _ ≤ K * ∫⁻ k, volume (points U) * largeChildFunction r U c k
        ∂gffLaw U (fun _ => c) :=
      mul_le_mul' le_rfl (lintegral_mono (childSum_wideArea_le U c r))
    _ = K * (volume (points U) * (gffLaw U (fun _ => c))
        {k | LargeChild U (rootLayer U c k) r}) := by
      rw [lintegral_const_mul _ (measurable_localFunction_at hf U c),
        lintegral_largeChildFunction hF]
    _ ≤ K * (volume (points U) * (K * volume (points U))) :=
      mul_le_mul' le_rfl (mul_le_mul' le_rfl (hb U hU c))
    _ = _ := by ring

#print axioms grandchild_expectation_le

end CriticalFK.P38
