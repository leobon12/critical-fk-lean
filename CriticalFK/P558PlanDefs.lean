import CriticalFK.P558Scales
import CriticalFK.I01StandardPaths

/-! Concrete readers and analytic bridges used by the P558 decomposition. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical BigOperators ENNReal BoundedContinuousFunction
namespace CriticalFK.P558
open I01

/-- A compatible metric for testing equality of J1 paths. -/
abbrev pathMetric : MetricSpace S12.SidePath := TopologicalSpace.metrizableSpaceMetric _
attribute [local instance] pathMetric

/-- A bounded continuous, injective area coordinate, including infinite area. -/
def massCode (v : ℝ≥0∞) : ℝ := ENNReal.orderIsoUnitIntervalBirational v

theorem continuous_massCode : Continuous massCode :=
  continuous_subtype_val.comp ENNReal.orderIsoUnitIntervalBirational.toHomeomorph.continuous

theorem massCode_injective : Function.Injective massCode := by
  intro x y h
  exact ENNReal.orderIsoUnitIntervalBirational.injective (Subtype.ext h)

def treeArea (T : S12.PrimaryInput) (a : S12.Address) : ℝ≥0∞ :=
  Sum.elim (fun _ => 0) (fun v => v.2.2.2.2.2.1) (T a)

theorem continuous_treeArea (a : S12.Address) : Continuous (fun T => treeArea T a) := by
  apply Continuous.comp _ (continuous_apply a)
  apply continuous_sum_dom.mpr
  constructor <;> fun_prop

theorem measurable_treeArea (a : S12.Address) : Measurable (fun T => treeArea T a) := by
  apply Measurable.comp _ (measurable_pi_apply a)
  exact measurable_const.sumElim (by fun_prop)

theorem treeArea_limit (z : PrimaryLimit) (a : S12.Address) :
    treeArea z.tree a = z.area a := by
  simp only [treeArea, PrimaryLimit.area, PrimaryLimit.node]
  cases z.tree a <;> rfl

def finiteArea {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    (j : ℕ) (ω : Ω) (a : S12.Address) : ℝ≥0∞ :=
  treeArea (finitePrimary (p.finite j ω) (p.scale j) (pairAreaUnit (p.scale j))) a

def finiteChildTotal {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    (a : S12.Address) (j : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ∑' k, finiteArea p j ω (childAddress a k)

def finiteChildPartial {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    (a : S12.Address) (N j : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range N, finiteArea p j ω (childAddress a k)

theorem measurable_finiteArea {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    (h : IsPrimaryExtraction p) (j : ℕ) (a : S12.Address) :
    Measurable (fun ω => finiteArea p j ω a) :=
  (measurable_treeArea a).comp (h.2.2.2.2.2.1.1.1 j)

theorem measurable_limitArea {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    (h : IsPrimaryExtraction p) (a : S12.Address) :
    Measurable (fun ω => (p.limit ω).area a) := by
  have hm : Measurable (fun ω => treeArea (p.limit ω).tree a) :=
    (measurable_treeArea a).comp h.2.2.1.2.1
  simpa only [treeArea_limit] using hm

theorem tendsto_finiteArea {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    (h : IsPrimaryExtraction p) :
    ∀ᵐ ω ∂p.law, ∀ a, Tendsto (fun j => finiteArea p j ω a) atTop
      (𝓝 ((p.limit ω).area a)) := by
  filter_upwards [h.2.2.2.2.2.2.2.1] with ω hω
  intro a
  have hc : Continuous (Sum.elim (fun _ : Unit => (0 : ℝ≥0∞))
      (fun v : S12.PrimaryNode => v.2.2.2.2.2.1)) := by
    apply continuous_sum_dom.mpr
    constructor <;> fun_prop
  rw [← treeArea_limit]
  exact (hc.tendsto ((p.limit ω).tree a)).comp (hω a).2.2.2

/-- The continuous error test is zero exactly when its two arguments agree. -/
def clippedDistance {X E : Type*} [TopologicalSpace X] [PseudoMetricSpace E]
    (f g : X → E) (hf : Continuous f) (hg : Continuous g) : X →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => min 1 (dist (f x) (g x)))
    (continuous_const.min (hf.dist hg)) 1 (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (by norm_num) dist_nonneg)]
      exact min_le_left _ _)

theorem clippedDistance_nonneg {X E : Type*} [TopologicalSpace X] [PseudoMetricSpace E]
    (f g : X → E) (hf : Continuous f) (hg : Continuous g) (x : X) :
    0 ≤ clippedDistance f g hf hg x := le_min (by norm_num) dist_nonneg

theorem clippedDistance_eq_zero {X E : Type*} [TopologicalSpace X] [MetricSpace E]
    (f g : X → E) (hf : Continuous f) (hg : Continuous g) (x : X) :
    clippedDistance f g hf hg x = 0 ↔ f x = g x := by
  change min 1 (dist (f x) (g x)) = 0 ↔ _
  simp only [min_eq_iff, dist_eq_zero]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩)
    · norm_num at h
    · exact h
  · intro h
    simp [h]

def scalarError (c : FiniteChartCode) (b : Fin c.blocks) (k : ℕ) : BlockJoint c →ᵇ ℝ :=
  clippedDistance (fun z => (z.2.1 b).1.1 k)
    (fun z => (scaleParameter c b z.2.2.1).1 k)
    (by fun_prop) ((continuous_apply k).comp <|
      continuous_fst.comp <| (continuous_scaleParameter c b).comp (by fun_prop))

def pathError (c : FiniteChartCode) (b : Fin c.blocks) (k : ℕ) : BlockJoint c →ᵇ ℝ :=
  clippedDistance (fun z => (z.2.1 b).1.2 k)
    (fun z => (scaleParameter c b z.2.2.1).2 k)
    (by fun_prop) ((continuous_apply k).comp <|
      continuous_snd.comp <| (continuous_scaleParameter c b).comp (by fun_prop))

theorem measurable_scalarError (c : FiniteChartCode) (b : Fin c.blocks) (k : ℕ) :
    Measurable (scalarError c b k) := by
  change Measurable (fun z : BlockJoint c =>
    min 1 (dist ((z.2.1 b).1.1 k) ((scaleParameter c b z.2.2.1).1 k)))
  have h := measurable_scaleParameter c b
  fun_prop

theorem measurable_pathError (c : FiniteChartCode) (b : Fin c.blocks) (k : ℕ) :
    Measurable (pathError c b k) := by
  change Measurable (fun z : BlockJoint c =>
    min 1 (dist ((z.2.1 b).1.2 k) ((scaleParameter c b z.2.2.1).2 k)))
  have h := measurable_scaleParameter c b
  fun_prop

/-- A nonnegative continuous test vanishing in mean before a weak limit
vanishes almost surely after the limit. -/
theorem ae_zero_of_weakLimit {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : ℕ → Measure X} {ν : Measure X}
    (h : S03.WeakLimit μ ν) (f : X →ᵇ ℝ) (hm : Measurable f) (hf : ∀ x, 0 ≤ f x)
    (ht : Tendsto (fun j => ∫ x, f x ∂μ j) atTop (𝓝 0)) :
    ∀ᵐ x ∂ν, f x = 0 := by
  let := h.2.1
  have he : ∫ x, f x ∂ν = 0 := tendsto_nhds_unique (h.2.2 f) ht
  have hi : Integrable (fun x => f x) ν :=
    (integrable_const ‖f‖).mono' hm.aestronglyMeasurable
      (ae_of_all _ fun x => f.norm_coe_le_norm x)
  exact (integral_eq_zero_iff_of_nonneg hf hi).1 he

/-- The common bound for finite affine-row errors. The constant term and
each discrepancy are divided by P; all coordinate tests are bounded by one. -/
def discrepancyBound (c : FiniteChartCode) (C : ℝ)
    (x : PalmSample) (P : ℝ) (m : MosaicMarks) : ℝ :=
  min 1 (C * ((1 + ∑ i, |((chartCoordinates c.key x P m).e i : ℝ)|) / P))

#print axioms continuous_massCode
#print axioms tendsto_finiteArea
#print axioms ae_zero_of_weakLimit
end CriticalFK.P558
