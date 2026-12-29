import CriticalFK.P46FiniteLength
import CriticalFK.P46Internal
import CriticalFK.P46PlanarCharts

/-! Deterministic internal metric calculus for a simultaneously pasted chart. -/
noncomputable section
open Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P46
open P02 ST2

abbrev metricRead (M : MetricRule) (H : HMinusOne) (V : Window) : Distance V :=
  M V (restrictField V (localField 2 H))

def InternalAtlas (M : MetricRule) (H : HMinusOne) (O : Window) : Prop :=
  IsLocalLengthMetric (metricRead M H O) ∧
    ∀ V : Window, ∀ hVO : V ≤ O, ∀ x y : V,
      metricRead M H V (x, y) = internalDistance (metricRead M H O)
        {z | z.1 ∈ points V} (windowInclusion hVO x) (windowInclusion hVO y)

theorem atlas_self {M : MetricRule} {H : HMinusOne} {O V : Window}
    (h : InternalAtlas M H O) (hVO : V ≤ O) (x : V) : metricRead M H V (x, x) = 0 := by
  rw [h.2 V hVO]
  exact internalDistance_self _ h.1 x.2

theorem atlas_triangle {M : MetricRule} {H : HMinusOne} {O V : Window}
    (h : InternalAtlas M H O) (hVO : V ≤ O) (x y z : V) :
    metricRead M H V (x, z) ≤ metricRead M H V (x, y) + metricRead M H V (y, z) := by
  simp only [h.2 V hVO]
  exact internalDistance_triangle _ h.1 _ _ _ _

theorem atlas_mono {M : MetricRule} {H : HMinusOne} {O U V : Window}
    (h : InternalAtlas M H O) (hUO : U ≤ O) (hVU : V ≤ U) (x y : V) :
    metricRead M H U (windowInclusion hVU x, windowInclusion hVU y) ≤
      metricRead M H V (x, y) := by
  rw [h.2 U hUO, h.2 V (hVU.trans hUO)]
  exact internalDistance_anti _ (fun z hz => hVU hz) _ _

theorem atlas_locally_eq {M : MetricRule} {H : HMinusOne} {O V : Window}
    (h : InternalAtlas M H O) (hVO : V ≤ O) (x : V) :
    ∃ N ∈ 𝓝 x, ∀ y ∈ N, ∀ z ∈ N,
      metricRead M H V (y, z) = restrictDistance hVO (metricRead M H O) (y, z) := by
  obtain ⟨N, hn, _, he⟩ := internalDistance_locally_eq _ h.1
    {z | z.1 ∈ points V} (V.isOpen.preimage continuous_subtype_val)
    (windowInclusion hVO x) x.2
  refine ⟨windowInclusion hVO ⁻¹' N,
    (windowInclusion hVO).continuous.continuousAt.preimage_mem_nhds hn, ?_⟩
  intro y hy z hz
  rw [h.2 V hVO]
  exact he _ hy _ hz

theorem atlas_le_of_local_off_finite {M : MetricRule} {H : HMinusOne} {O V : Window}
    (h : InternalAtlas M H O) (hVO : V ≤ O)
    (d : Distance V) (hd0 : ∀ x, d (x, x) = 0)
    (hdt : ∀ x y z, d (x, z) ≤ d (x, y) + d (y, z)) (F : Finset V)
    (hloc : ∀ x : V, x ∉ F → ∃ N ∈ 𝓝 x, ∀ y ∈ N, ∀ z ∈ N,
      d (y, z) ≤ restrictDistance hVO (metricRead M H O) (y, z)) (x y : V) :
    d (x, y) ≤ metricRead M H V (x, y) := by
  rw [h.2 V hVO]
  refine le_iInf fun p => le_iInf fun h0 => le_iInf fun h1 => le_iInf fun hp => ?_
  let q : C(unitInterval, V) := ⟨fun t => ⟨(p t).1, hp t⟩,
    (continuous_subtype_val.comp p.continuous).subtype_mk _⟩
  have hq0 : q 0 = x := Subtype.ext (congrArg (fun z : O => z.1) h0)
  have hq1 : q 1 = y := Subtype.ext (congrArg (fun z : O => z.1) h1)
  have heq : (windowInclusion hVO).comp q = p := by ext t; rfl
  have hh := distance_le_curveLength_off_finite d (restrictDistance hVO (metricRead M H O))
    hd0 hdt (restrictDistance_metric hVO _ h.1.metric) F hloc q
  simpa only [hq0, hq1, curveLength_restrict, heq] using hh

end CriticalFK.P46
