import CriticalFK.P02ContinuousInternal
import CriticalFK.P02RegularGeometry
import PositiveQMetric.Metric.PlanarBridge

/-! The reference metric, internalized on any open window, has the complete
local length geometry, including local minimizers and infinite component gaps. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal
namespace CriticalFK.P02

/-- A continuous distance dominating a compatible metric has that topology. -/
theorem isHomeomorph_metric_pt {U : Window} (E : PositiveQMetric.ExtMetric U)
    (hc : Continuous E) {X : Type*} [EMetricSpace X] (e : U ≃ₜ X)
    (hle : ∀ x y, edist (e x) (e y) ≤ E (x, y)) : IsHomeomorph E.pt := by
  have hp : Continuous E.pt := EMetric.continuous_iff.mpr (by
    intro x ε hε
    have ho : IsOpen {y : U | E (y, x) < ε} :=
      isOpen_lt (hc.comp (continuous_id.prodMk continuous_const)) continuous_const
    obtain ⟨δ, hδ, hb⟩ := EMetric.mem_nhds_iff.mp (ho.mem_nhds (show x ∈ {y : U | E (y, x) < ε} from by simpa using hε))
    exact ⟨δ, hδ, fun y hy => hb hy⟩)
  have hg : LipschitzWith 1 (fun x : E.Space => e (E.val x)) := by
    intro x y
    change edist (e (E.val x)) (e (E.val y)) ≤ (1 : ℝ≥0∞) * E (E.val x, E.val y)
    simpa only [one_mul] using hle (E.val x) (E.val y)
  have hv : Continuous E.val := by
    simpa only [Function.comp_def, e.symm_apply_apply] using e.symm.continuous.comp hg.continuous
  let f : U ≃ₜ E.Space :=
    { toEquiv := ⟨E.pt, E.val, fun _ => rfl, fun _ => rfl⟩
      continuous_toFun := hp
      continuous_invFun := hv }
  exact f.isHomeomorph

theorem planar_internal_homeomorph (d : SupercriticalLQGUniqueness.LSCMetric)
    (hl : d.IsLengthSpace) (hf : ∀ x y : ℂ, d.1 (x, y) < ∞)
    (ht : IsHomeomorph d.pt) (U : Window) :
    IsHomeomorph ((PositiveQMetric.LSCMetric.ofPlanar d).toExtMetric.internalMetric
      (U : Set ℂ)).pt := by
  let E := (PositiveQMetric.LSCMetric.ofPlanar d).toExtMetric.internalMetric (U : Set ℂ)
  let f : E.Space → d.Space := fun x => d.pt (E.val x)
  have hEf : ∀ x y : U, E (x, y) = d.internal U (x, y) :=
    fun x y => PositiveQMetric.LSCMetric.ofPlanar_internal d U (x, y)
  have hc : Continuous E := by
    convert continuous_internal d hl hf ht U using 1
    ext p
    exact hEf p.1 p.2
  have hp : Continuous E.pt := EMetric.continuous_iff.mpr (by
    intro x ε hε
    have ho : IsOpen {y : U | E (y, x) < ε} :=
      isOpen_lt (hc.comp (continuous_id.prodMk continuous_const)) continuous_const
    obtain ⟨δ, hδ, hb⟩ := EMetric.mem_nhds_iff.mp (ho.mem_nhds (show x ∈ {y : U | E (y, x) < ε} from by simpa using hε))
    exact ⟨δ, hδ, fun y hy => hb hy⟩)
  have hg : LipschitzWith 1 f := by
    intro x y
    rw [ENNReal.coe_one, one_mul]
    exact (PositiveQMetric.LSCMetric.ofPlanar d).toExtMetric.le_internal U (E.val x, E.val y)
  have hdv : Continuous (fun x : d.Space => (show ℂ from x)) := by
    have he : ⇑(ht.homeomorph d.pt).symm = (fun x : d.Space => (show ℂ from x)) := by
      ext x
      apply ht.injective
      exact (ht.homeomorph d.pt).apply_symm_apply x
    rw [← he]
    exact (ht.homeomorph d.pt).symm.continuous
  have hv : Continuous E.val := by
    exact (hdv.comp hg.continuous).subtype_mk (fun x => (E.val x).2)
  let e : U ≃ₜ E.Space :=
    { toEquiv := ⟨E.pt, E.val, fun _ => rfl, fun _ => rfl⟩
      continuous_toFun := hp
      continuous_invFun := hv }
  exact e.isHomeomorph

theorem planar_internal_local_length (d : SupercriticalLQGUniqueness.LSCMetric)
    (hl : d.IsLengthSpace) (hf : ∀ x y : ℂ, d.1 (x, y) < ∞)
    (ht : IsHomeomorph d.pt) (U : Window) :
    IsLocalLengthMetric (⟨d.internal U, continuous_internal d hl hf ht U⟩ : Distance U) := by
  apply isLocalLengthMetric_of_regular _
    ((PositiveQMetric.LSCMetric.ofPlanar d).toExtMetric.internalMetric (U : Set ℂ))
  · exact PositiveQMetric.LSCMetric.ofPlanar_internal d U
  · exact PositiveQMetric.ExtMetric.internalMetric_isLength _ _
  · exact planar_internal_homeomorph d hl hf ht U

theorem reference_internal_local_length
    (ξ : Ioi (0 : ℝ)) (D : DGMetric) (hD : IsCriticalDG ξ D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → LQGMetric.DistC) (hh : LQGMetric.IsGFFPlusCont h P) :
    ∀ᵐ ω ∂P, ∀ U : Window, ∃ d : Distance U,
      (∀ p, d p = (D (h ω)).internal U p) ∧ IsLocalLengthMetric d := by
  filter_upwards [reference_length ξ D hD P h hh,
    P01.critical_topology hD.1 hD.2 P h hh] with ω hl ht
  exact fun U => ⟨⟨_, continuous_internal _ hl ht.1 ht.2 U⟩,
    fun _ => rfl, planar_internal_local_length _ hl ht.1 ht.2 U⟩

end CriticalFK.P02
