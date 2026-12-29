import CriticalFK.S44StatementsMap
import Mathlib.Topology.Order.IntermediateValue

/-! The full range of a tour is the trunk together with the rings it visits. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P468
open S44

theorem tour_clock_onto {ψ : HField} {g : S05.Geometry} (hg : IsTour ψ g) (u : ℝ≥0) :
    ∃ t, g.clock t = u := by
  obtain ⟨T, hT⟩ := (hg.clock.2.2.2.eventually (eventually_ge_atTop u)).exists
  have hu : u ∈ Icc (g.clock 0) (g.clock T) := ⟨by rw [hg.clock.2.2.1]; exact zero_le, hT⟩
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc (show 0 ≤ T from zero_le)
    hg.clock.1.continuousOn hu
  exact ⟨t, ht⟩

theorem tour_trunk_range {ψ : HField} {g : S05.Geometry} (hg : IsTour ψ g) :
    range (trunkAt ψ) ⊆ range g.full := by
  rintro _ ⟨u, rfl⟩
  let A := {t | g.clock t = u}
  have hA : IsClosed A := isClosed_eq hg.clock.1 continuous_const
  have hn : A.Nonempty := tour_clock_onto hg u
  have hb : BddBelow A := ⟨0, fun _ _ => zero_le⟩
  have hm : sInf A ∈ A := hA.csInf_mem hn hb
  have hfree : ¬ InTour g (sInf A) := by
    rintro ⟨j, a, b, hj, ht⟩
    obtain ⟨n, _, hh⟩ := hg.tours j a b hj
    have ha : a ∈ A := by
      change g.clock a = u
      rw [hh.still a ⟨le_rfl, hh.lt.le⟩, ← hh.still (sInf A) ⟨ht.1.le, ht.2.le⟩]
      exact hm
    exact (csInf_le hb ha).not_gt ht.1
  refine ⟨sInf A, ?_⟩
  rw [(hg.off _ hfree).1, hg.trunk]
  exact congrArg (trunkAt ψ) hm

theorem tour_range {ψ : HField} {g : S05.Geometry} (hg : IsTour ψ g) :
    range g.full = range (trunkAt ψ) ∪ ⋃ n, ⋃ (_ : Met ψ n), ring ψ n := by
  apply Subset.antisymm
  · rintro _ ⟨t, rfl⟩
    by_cases ht : InTour g t
    · obtain ⟨j, a, b, hj, ht⟩ := ht
      obtain ⟨n, hn, hh⟩ := hg.tours j a b hj
      exact Or.inr (mem_iUnion₂.2 ⟨n, hn, hh.onto ▸ mem_image_of_mem g.full ⟨ht.1.le, ht.2.le⟩⟩)
    · exact Or.inl ⟨g.clock t, ((hg.off _ ht).1.trans (hg.trunk _)).symm⟩
  · rintro z (ht | hl)
    · exact tour_trunk_range hg ht
    · obtain ⟨n, hn, hz⟩ := mem_iUnion₂.1 hl
      obtain ⟨j, ⟨a, b, _, hh⟩, _⟩ := hg.all n hn
      rw [← hh.onto] at hz
      exact image_subset_range _ _ hz

theorem tour_range_closed {ψ : HField} {g : S05.Geometry} (hg : IsTour ψ g) :
    IsClosed (range g.full) := by
  have hc := (hg.far.mono_left (cocompact_le_atTop : cocompact ℝ≥0 ≤ atTop)).isCompact_insert_range_of_cocompact
    (OnePoint.continuous_coe.comp hg.full.1)
  have he : pt ⁻¹' insert pole (range (fun t => pt (g.full t))) = range g.full := by
    ext z
    simp only [mem_preimage, mem_insert_iff, mem_range]
    constructor
    · rintro (hz | ⟨t, ht⟩)
      · exact (OnePoint.coe_ne_infty z hz).elim
      · exact ⟨t, OnePoint.coe_injective ht⟩
    · rintro ⟨t, rfl⟩
      exact Or.inr ⟨t, rfl⟩
  rw [← he]
  exact hc.isClosed.preimage OnePoint.continuous_coe

end CriticalFK.P468

#print axioms CriticalFK.P468.tour_range

#print axioms CriticalFK.P468.tour_range_closed
