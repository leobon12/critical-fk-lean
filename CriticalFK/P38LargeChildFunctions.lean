import CriticalFK.P38LargeCell
import CriticalFK.P38ExpectedNode
import CriticalFK.P38AreaTest

/-! Measurable nonnegative observables for large children and the area of
a large parent. These are suitable for conditional expectation transfer. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal Classical

namespace CriticalFK.P38
open S10

def largeChildFunction (r : ℝ) (V : Window) (c : ℝ) (k : Fld V) : ℝ≥0∞ :=
  if LargeChild V (rootLayer V c k) r then 1 else 0

def wideArea (r : ℝ) (V : Window) : ℝ≥0∞ :=
  if r < Metric.diam (points V) then volume (points V) else 0

def wideAreaFunction (r : ℝ) (V : Window) (_c : ℝ) (_k : Fld V) : ℝ≥0∞ := wideArea r V

theorem measurableSet_largeChild_pair (r : ℝ) :
    MeasurableSet {p : Window × Layer | LargeChild p.1 p.2 r} := by
  simp only [LargeChild, ofPred_exists]
  exact MeasurableSet.iUnion fun i => measurableSet_lt measurable_const
    (measurable_window_diam.comp (P202.measurable_cell i))

theorem measurable_wideArea (r : ℝ) : Measurable (wideArea r) :=
  measurable_window_volume.ite (measurableSet_lt measurable_const measurable_window_diam)
    measurable_const

theorem measurableLocal_largeChildFunction (hF : TwoValuedFamilySpec twoValuedFamily)
    (r : ℝ) : MeasurableLocalFunction (largeChildFunction r) := by
  intro W
  have hh : MeasurableSet {p : Window × ℝ × Fld W |
      LargeChild p.1 (P202.firstLayer W p) r} :=
    (measurable_fst.prodMk (P202.measurable_firstLayer hF W)) (measurableSet_largeChild_pair r)
  have hle : MeasurableSet {p : Window × ℝ × Fld W | p.1 ≤ W} :=
    measurable_fst (Lib.N25_1.measurableSet_le_window W)
  have hm : Measurable fun p : Window × ℝ × Fld W =>
      if p.1 ≤ W then (if LargeChild p.1 (P202.firstLayer W p) r then (1 : ℝ≥0∞) else 0)
      else 0 := (measurable_const.ite hh measurable_const).ite hle measurable_const
  convert hm using 1
  funext p
  by_cases hp : p.1 ≤ W
  · simp only [ite_eq_left hp, largeChildFunction, P202.firstLayer_of_le hp]
  · simp only [ite_eq_right hp]

theorem measurableLocal_wideAreaFunction (r : ℝ) :
    MeasurableLocalFunction (wideAreaFunction r) := by
  intro W
  exact ((measurable_wideArea r).comp measurable_fst).ite
    (measurable_fst (Lib.N25_1.measurableSet_le_window W)) measurable_const

theorem measurableLocalFunction_mul {f : (V : Window) → ℝ → Fld V → ℝ≥0∞}
    (hf : MeasurableLocalFunction f) (q : ℝ≥0∞) :
    MeasurableLocalFunction (fun V c k => q * f V c k) := by
  intro W
  convert (hf W).const_mul q using 1
  funext p
  split_ifs <;> simp

theorem largeChild_parent {V : Window} (hV : Bornology.IsBounded (points V))
    {A : Layer} {r : ℝ} (h : LargeChild V A r) : r < Metric.diam (points V) := by
  obtain ⟨i, hi⟩ := h
  exact hi.trans_le (Metric.diam_mono (cell_subset V A i) hV)

theorem lintegral_largeChildFunction (hF : TwoValuedFamilySpec twoValuedFamily)
    (U : Window) (c r : ℝ) :
    (∫⁻ k, largeChildFunction r U c k ∂gffLaw U (fun _ => c)) =
      (gffLaw U (fun _ => c)) {k | LargeChild U (rootLayer U c k) r} := by
  have hm : MeasurableSet {k | LargeChild U (rootLayer U c k) r} :=
    (measurable_rootLayer hF U c) (measurableSet_largeChild U r)
  change (∫⁻ k, {k | LargeChild U (rootLayer U c k) r}.indicator
    (fun _ => (1 : ℝ≥0∞)) k ∂gffLaw U (fun _ => c)) = _
  rw [lintegral_indicator hm, lintegral_const]
  simp

theorem largeChild_expectation_le_wide (hF : TwoValuedFamilySpec twoValuedFamily)
    {U : Window} (hU : P25.BoundedDisk U) (c r : ℝ) (K : ℝ≥0∞)
    (hb : (gffLaw U (fun _ => c)) {k | LargeChild U (rootLayer U c k) r} ≤
      K * volume (points U)) :
    (∫⁻ k, largeChildFunction r U c k ∂gffLaw U (fun _ => c)) ≤
      ∫⁻ k, K * wideAreaFunction r U c k ∂gffLaw U (fun _ => c) := by
  have : IsProbabilityMeasure (gffLaw U (fun _ => c)) :=
    P202.isProbability_gff (P201.adm hU.2) c
  by_cases hw : r < Metric.diam (points U)
  · simpa only [lintegral_largeChildFunction hF, wideAreaFunction, wideArea, ite_eq_left hw,
      lintegral_const, measure_univ, mul_one] using hb
  · have hz (k : Fld U) : largeChildFunction r U c k = 0 := by
      exact if_neg (fun hh => hw (largeChild_parent hU.2 hh))
    simp only [hz, lintegral_zero, zero_le]

#print axioms largeChild_expectation_le_wide

end CriticalFK.P38
