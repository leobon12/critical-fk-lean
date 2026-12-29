import CriticalFK.P614LoopChart
import CriticalFK.P614Mobius
import CriticalFK.P614Coupling
import CriticalFK.P38CollectionAction
import CriticalFK.S43Statements

/-! Transfer from bounded loops to every spherical loop. A countable
family of conformal charts handles loops through the original pole. -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint

namespace CriticalFK.P614
open ST3 (Loop LoopCollection Occurrence occurrenceLoop mapCollection)

/-- Simultaneous bounded-loop regularity in a countable family of charts
covers every simple loop. No measurability of `Regular` is assumed. -/
theorem ae_regular_of_bounded
    (ν : ProbabilityMeasure LoopCollection)
    (hs : ∀ᵐ Γ ∂(ν : Measure LoopCollection), Γ.IsSimpleDisjoint)
    (hm : ∀ z : ℂ, ν.map (mapCollection (Lib.SphereTopology.toPole z)) = ν)
    (hb : ∀ᵐ Γ ∂(ν : Measure LoopCollection), ∀ i : Occurrence Γ,
      (∃ r : ℝ, (occurrenceLoop i).trace ⊆ S43.disk r) →
        Regular (pt ⁻¹' (occurrenceLoop i).trace)) :
    ∀ᵐ Γ ∂(ν : Measure LoopCollection), ∀ i : Occurrence Γ,
      Regular (pt ⁻¹' (occurrenceLoop i).trace) := by
  have hall : ∀ n : ℕ, ∀ᵐ Γ ∂(ν : Measure LoopCollection),
      ∀ i : Occurrence Γ,
        (∃ r : ℝ, Lib.SphereTopology.toPole (TopologicalSpace.denseSeq ℂ n) ''
          (occurrenceLoop i).trace ⊆ S43.disk r) →
        Regular (pt ⁻¹' (Lib.SphereTopology.toPole (TopologicalSpace.denseSeq ℂ n) ''
          (occurrenceLoop i).trace)) := by
    intro n
    let f := Lib.SphereTopology.toPole (TopologicalSpace.denseSeq ℂ n)
    have he : (ν : Measure LoopCollection).map (mapCollection f) = ν :=
      congrArg (fun μ : ProbabilityMeasure LoopCollection => (μ : Measure LoopCollection))
        (hm (TopologicalSpace.denseSeq ℂ n))
    have ht := ae_of_ae_map (ST3.mapCollection_continuous f).measurable.aemeasurable
      (he.symm ▸ hb)
    filter_upwards [ht] with Γ hΓ i hi
    obtain ⟨e, he⟩ := ST3.mapCollection_spec f Γ
    have hr := hΓ (e i)
    rw [he, P38.loop_map_trace] at hr
    exact hr hi
  filter_upwards [hs, ae_all_iff.2 hall] with Γ hΓ hh i
  obtain ⟨n, hn⟩ := loop_omits_dense_point (hΓ.1 i)
  exact regular_of_toPole (P170.trace_isClosed _) (TopologicalSpace.denseSeq ℂ n)
    (hh n i (loop_bounded_in_chart hn))

theorem toPole_law_invariant (hm : S43.WholePlaneMobius)
    {ν : ProbabilityMeasure LoopCollection} (hν : S43.IsWholePlaneNestedCLE4 ν)
    (z : ℂ) : ν.map (mapCollection (Lib.SphereTopology.toPole z)) = ν := by
  apply hm ν hν 0 1 1 (-z) (by simp)
  intro w hw
  have hn : w - z ≠ 0 := by simpa only [one_mul, ← sub_eq_add_neg] using hw
  change Lib.SphereTopology.toPole z (pt w) = pt _
  rw [Lib.SphereTopology.toPole_apply_pt, Lib.SphereTopology.invert_pt_of_ne hn]
  simp only [zero_mul, zero_add, one_mul, one_div, sub_eq_add_neg]

/-- Local agreement with large disks, together with spherical conformal
invariance, transfers disk-loop regularity to the whole-plane law. The
three S43 inputs remain explicit until their owner's proofs are available. -/
theorem ae_regular_whole_of_disks
    (hc : S43.WholePlaneLocalCoupling) (hm : S43.WholePlaneMobius)
    (hs : S43.WholePlane)
    {ν : ProbabilityMeasure LoopCollection} (hν : S43.IsWholePlaneNestedCLE4 ν)
    (hp : ∀ R : ℝ, 0 < R → ∀ μ : ProbabilityMeasure LoopCollection,
      S43.IsNestedCLE4In (S43.disk R) μ →
      ∀ᵐ Γ ∂(μ : Measure LoopCollection), ∀ i : Occurrence Γ,
        Regular (pt ⁻¹' (occurrenceLoop i).trace)) :
    ∀ᵐ Γ ∂(ν : Measure LoopCollection), ∀ i : Occurrence Γ,
      Regular (pt ⁻¹' (occurrenceLoop i).trace) :=
  ae_regular_of_bounded ν (hs.2 ν hν).2.1 (toPole_law_invariant hm hν)
    (ae_occurrence_property_bounded hc hν
      (p := fun L => Regular (pt ⁻¹' L.trace)) hp)

end CriticalFK.P614
