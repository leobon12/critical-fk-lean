import CriticalFK.P38PointExpectation
import CriticalFK.P38LargeChildFunctions

/-! Probability comparisons for fresh events at a point-selected generation.
Weights can depend on the scale being considered; the fresh estimate is
propagated by summing conditional node expectations. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical ENNReal

namespace CriticalFK.P38
open S10

def localEventFunction (R : (V : Window) → ℝ → Fld V → Prop)
    (V : Window) (c : ℝ) (k : Fld V) : ℝ≥0∞ := if R V c k then 1 else 0

theorem measurable_localEventFunction {R : (V : Window) → ℝ → Fld V → Prop}
    (hR : MeasurableLocalProperty R) : MeasurableLocalFunction (localEventFunction R) := by
  classical
  intro W
  convert (measurable_const.ite (hR W) measurable_const :
    Measurable (fun p : Window × ℝ × Fld W =>
      if p.1 ≤ W ∧ R p.1 p.2.1 (restrictField p.1 p.2.2) then (1 : ℝ≥0∞) else 0)) using 1
  funext p
  simp only [localEventFunction, ite_and]

def pointEvent (R : (V : Window) → ℝ → Fld V → Prop)
    (z : ℂ) (n : ℕ) (U : Window) (c : ℝ) : Set (Fld U) :=
  {k | R (pointState U c k z n).1 (pointState U c k z n).2
    (restrictField (pointState U c k z n).1 k)}

theorem measurableSet_pointEvent (hF : TwoValuedFamilySpec twoValuedFamily)
    {R : (V : Window) → ℝ → Fld V → Prop} (hR : MeasurableLocalProperty R)
    (z : ℂ) (n : ℕ) (U : Window) (c : ℝ) :
    MeasurableSet (pointEvent R z n U c) := by
  have hm := (measurable_pointState hF U n).comp
    ((measurable_const.prodMk measurable_id).prodMk measurable_const :
      Measurable fun k : Fld U => ((c, k), z))
  have he := (hm.fst.prodMk (hm.snd.prodMk measurable_id)) (hR U)
  convert he using 1
  ext k
  simp only [pointEvent, mem_ofPred_eq, mem_preimage, Function.comp_apply, id_eq,
    pointState]
  exact ⟨fun hk => ⟨node_domain_subset_root U c k _, hk⟩, And.right⟩

theorem lintegral_localEventFunction {R : (V : Window) → ℝ → Fld V → Prop}
    (hR : MeasurableLocalProperty R) (U : Window) (c : ℝ) (a : ℝ≥0∞)
    (μ : Measure (Fld U)) :
    (∫⁻ k, a * localEventFunction R U c k ∂μ) = a * μ {k | R U c k} := by
  change (∫⁻ k, a * {k | R U c k}.indicator (fun _ => (1 : ℝ≥0∞)) k ∂μ) = _
  rw [lintegral_const_mul _ (measurable_const.indicator (localProperty_at hR U c)),
    lintegral_indicator_const (localProperty_at hR U c), one_mul]

theorem lintegral_pointEventFunction (hF : TwoValuedFamilySpec twoValuedFamily)
    {R : (V : Window) → ℝ → Fld V → Prop} (hR : MeasurableLocalProperty R)
    (z : ℂ) (n : ℕ) (U : Window) (c : ℝ) (a : ℝ≥0∞) (μ : Measure (Fld U)) :
    (∫⁻ k, pointFunction (fun V d l => a * localEventFunction R V d l) z n U c k ∂μ) =
      a * μ (pointEvent R z n U c) := by
  change (∫⁻ k, a * (pointEvent R z n U c).indicator (fun _ => (1 : ℝ≥0∞)) k ∂μ) = _
  rw [lintegral_const_mul _ (measurable_const.indicator (measurableSet_pointEvent hF hR z n U c)),
    lintegral_indicator_const (measurableSet_pointEvent hF hR z n U c), one_mul]

theorem point_event_measure_le (hF : TwoValuedFamilySpec twoValuedFamily)
    {B : Window} {z : ℂ} {R S : (V : Window) → ℝ → Fld V → Prop}
    (hR : MeasurableLocalProperty R) (hS : MeasurableLocalProperty S) (a b : ℝ≥0∞)
    (hfresh : ∀ V : Window, P25.BoundedDisk V → V ≤ B → z ∈ points V → ∀ c : ℝ,
      a * (gffLaw V (fun _ => c)) {k | R V c k} ≤
        b * (gffLaw V (fun _ => c)) {k | S V c k})
    {U : Window} (hU : P25.BoundedDisk U) (hUB : U ≤ B)
    (c : ℝ) (hz : z ∈ points U) (n : ℕ) :
    a * (gffLaw U (fun _ => c)) (pointEvent R z n U c) ≤
      b * (gffLaw U (fun _ => c)) (pointEvent S z n U c) := by
  have he := pointFunction_expectation_le hF
    (measurableLocalFunction_mul (measurable_localEventFunction hR) a)
    (measurableLocalFunction_mul (measurable_localEventFunction hS) b)
    (B := B) (z := z) (fun V hV hVB hz d => by
      simpa only [lintegral_localEventFunction hR, lintegral_localEventFunction hS] using
        hfresh V hV hVB hz d) hU hUB c hz n
  simpa only [lintegral_pointEventFunction hF hR, lintegral_pointEventFunction hF hS] using he

#print axioms point_event_measure_le

end CriticalFK.P38
