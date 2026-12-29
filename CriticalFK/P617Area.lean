import CriticalFK.P613Exterior
import CriticalFK.P53Selector

/-! P617: deterministic area accounting for a cut with a null seam. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P617
open S49 ST3 InteractingSLE.WangWu

theorem critical_area_eq {W : Window} (h : Fld W) :
    S41.area 2 h = S01.criticalChaos h := ite_eq_left rfl

theorem area_supported {W : Window} (h : Fld W) :
    S41.area 2 h (points W)ᶜ = 0 := by
  rw [critical_area_eq]
  exact (P53.criticalChaos_localMeasure h).1

/-- Continuity on the field's window suffices for an actual pushforward. -/
theorem area_aemeasurable {W : Window} (h : Fld W) {f : ℂ → ℂ}
    (hf : ContinuousOn f (points W)) : AEMeasurable f (S41.area 2 h) := by
  have hg : Measurable ((points W).piecewise f (fun _ => 0)) :=
    hf.measurable_piecewise continuousOn_const W.isOpen.measurableSet
  have hs : ∀ᵐ z ∂S41.area 2 h, z ∈ points W := by
    exact ae_iff.mpr (area_supported h)
  apply hg.aemeasurable.congr
  filter_upwards [hs] with z hz
  exact piecewise_eq_of_mem _ _ _ hz

theorem chart_mass {W V : Window} {h : Fld W} {k : Fld V}
    {f : ℂ → ℂ} {U : Set ℂ} (hf : ContinuousOn f (points V))
    (he : (S41.area 2 k).map f = (S41.area 2 h).restrict U) :
    mass 2 k = S41.area 2 h U := by
  have hm := Measure.map_apply_of_aemeasurable (area_aemeasurable k hf) MeasurableSet.univ
  rw [he, Measure.restrict_apply MeasurableSet.univ] at hm
  simpa only [S49.mass, univ_inter, preimage_univ] using hm.symm

theorem sphere_rim_zero {r : Rec deletedPlane}
    (H : LoopHole deletedPlane pole r.1.1.1 r.1.1.2 r.1.2 r.2.1 r.rim r.core) :
    r.rim.1 = 0 := by
  have hp : pole ∉ r.1.2.trace := by
    intro hp
    obtain ⟨z, -, he⟩ := H.sub hp
    exact OnePoint.coe_ne_infty z he
  obtain ⟨a, ha, -⟩ := H.outer
  exact norm_eq_zero.mp (P613.inverse_edge_sphere H.simple hp H.around ha).1

theorem sphere_side_masses {r : Rec deletedPlane}
    (H : LoopHole deletedPlane pole r.1.1.1 r.1.1.2 r.1.2 r.2.1 r.rim r.core) :
    mass 2 r.rim.core.1 = S41.area 2 r.1.1.1 (outside deletedPlane r.1.2) ∧
    mass 2 r.core.1 = S41.area 2 r.1.1.1 (inside r.1.2) := by
  obtain ⟨b, hb, -, -, hbi⟩ := H.inner
  have hi := chart_mass (by
    rw [P615.points_ringWin]
    exact hb.cont.mono subset_union_left) hbi
  obtain ⟨a, ha, -, -, -, harea⟩ := H.outer
  have hq := sphere_rim_zero H
  have hn : ‖r.rim.1‖ = 0 := by rw [hq, norm_zero]
  rw [hn] at ha
  have hao := harea 0 (by simp [hn, radius])
  change (S41.area 2 r.rim.core.1).map a =
    (S41.area 2 r.1.1.1).restrict (a '' ring 0) at hao
  rw [ha.image] at hao
  exact ⟨chart_mass (by
    rw [P615.points_ringWin]
    exact ha.cont.mono subset_union_left) hao, hi⟩

theorem sphere_area_partition (L : Loop) :
    outside deletedPlane L ∪ inside L = points deletedPlane \ flat L.trace := by
  ext z
  have ho : pt z ∈ outer L → pt z ∉ L.trace :=
    fun h => connectedComponentIn_subset L.traceᶜ pole h
  change ((z ∈ points deletedPlane ∧ pt z ∈ outer L) ∨
    (¬ (pt z ∈ L.trace ∨ pt z ∈ outer L) ∧ z ≠ 0)) ↔
    z ∈ points deletedPlane ∧ pt z ∉ L.trace
  rw [S03F3.mem_deleted]
  tauto

theorem sphere_sides_disjoint (L : Loop) :
    Disjoint (outside deletedPlane L) (inside L) := by
  rw [disjoint_left]
  intro z ho hi
  exact hi.1 (Or.inr ho.2)

/-- Only the nullity of the seam is stochastic; the accounting is pathwise. -/
theorem area_of_null_seam (r : Rec deletedPlane)
    (H : LoopHole deletedPlane pole r.1.1.1 r.1.1.2 r.1.2 r.2.1 r.rim r.core)
    (hnull : S41.area 2 r.1.1.1 (flat r.1.2.trace) = 0) :
    mass 2 r.1.1.1 = mass 2 r.rim.core.1 + mass 2 r.core.1 := by
  obtain ⟨ho, hi⟩ := sphere_side_masses H
  rw [ho, hi]
  have hp : pole ∉ r.1.2.trace := by
    intro hp
    obtain ⟨z, -, he⟩ := H.sub hp
    exact OnePoint.coe_ne_infty z he
  have hinside : MeasurableSet (inside r.1.2) := by
    rw [inside, P615.flat_interior H.simple hp]
    exact (isOpen_jordanIn (P39.planeTrace_jordan H.simple hp)).measurableSet.diff
      (measurableSet_singleton 0)
  rw [← measure_union (sphere_sides_disjoint r.1.2) hinside,
    sphere_area_partition, measure_sdiff_null' (measure_mono_null inter_subset_right hnull)]
  exact (measure_of_measure_compl_eq_zero (area_supported r.1.1.1)).symm

#print axioms sphere_side_masses
#print axioms area_of_null_seam
end CriticalFK.P617
