import CriticalFK.P1054Image
import CriticalFK.P469Gauge
import CriticalFK.P611Hole
import CriticalFK.P439Outside

/-! P1054, part 4: the first loop as the rim of a compact hole of the half-plane. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1054
open S49 ST3 P889

variable {R : Reader} {p p' : MDuo} {s : Side} {σ : List ℕ} {v v' : S44.Node} {L L' : Loop} {hp : p.2 ∈ H} {hp' : p'.2 ∈ H}

/-- The whole disk as a hole in the first half-plane. -/
theorem hole_closed (hv : S44.cell s p.1 σ = some v) : closure (v.chart '' (pt '' (S41.closedH ∩ S41.closedH))) = v.chart '' closure half := by
  have hc := P468.cell_cont hv
  rw [inter_self]
  refine Subset.antisymm (closure_minimal (image_mono ?_) (isClosed_closure.isCompact.image_of_continuousOn hc).isClosed) ?_
  · rintro _ ⟨z, hz, rfl⟩; exact P439.pt_closed.2 hz
  · refine hc.image_closure.trans (closure_mono (image_mono (image_mono fun z hz => ?_)))
    exact le_of_lt (show 0 < z.im from hz)

theorem First.hole_geometry (F : First R p s σ v L hp) (hAt : p ∈ At s σ) :
    IsCompact (inNode v S41.closedH) ∧ inNode v S41.closedH ⊆ H ∧ p.2 ∈ interior (inNode v S41.closedH) ∧
      rootH p.2 '' flat L.trace = frontier (inNode v S41.closedH) := by
  have T := P612.twoSides_loop F.simple (pole_off F.sub)
  have hK : inNode v S41.closedH = flat (v.chart '' closure half) := by rw [inNode, hole_closed F.hv]
  have hC : v.chart '' closure half ⊆ half := by
    rintro _ ⟨q, hq, rfl⟩
    by_cases h : q ∈ half
    · exact (P468.cell_charted F.hv).maps h
    · have h1 : q ∈ frontier half := by rw [Lib.N7_4.frontier_half_eq]; exact ⟨hq, h⟩
      have h3 : P612.diskChart p.2 hp (v.chart q) ∈ L.trace := by rw [F.rim]; exact mem_image_of_mem _ (mem_image_of_mem _ h1)
      have h2 : P612.diskChart p.2 hp (v.chart q) ∈ disc := sub_disc F.sub h3
      rw [← P612.diskChart_half hp] at h2
      exact (P612.diskChart p.2 hp).injective.mem_set_image.1 h2
  have e : pt '' inNode v S41.closedH = v.chart '' closure half := by
    rw [hK]; exact image_preimage_eq_of_subset (hC.trans (image_subset_range _ _))
  have hcl : IsClosed (v.chart '' closure half) := (isClosed_closure.isCompact.image_of_continuousOn (P468.cell_cont F.hv)).isClosed
  have hc : IsCompact (inNode v S41.closedH) := (OnePoint.isClosed_image_coe.1 (e.symm ▸ hcl)).2
  have e2 : v.chart '' closure half = P612.rootChart p.2 hp '' (loopInterior L ∪ L.trace) := by
    rw [← F.image hAt]; exact ((P612.diskChart p.2 hp).symm_image_image _).symm
  refine ⟨hc, fun z hz => ?_, ?_, ?_⟩
  · obtain ⟨u, hu, h⟩ := hC (e ▸ mem_image_of_mem pt hz)
    exact OnePoint.coe_injective h ▸ hu
  · have ho : IsOpen (pt ⁻¹' (P612.rootChart p.2 hp '' loopInterior L)) :=
      ((P612.rootChart p.2 hp).isOpenMap _ T.openA).preimage OnePoint.continuous_coe
    refine mem_interior.2 ⟨_, fun z hz => ?_, ho, ⟨pt 0, F.around, P612.rootChart_zero hp⟩⟩
    rw [hK]
    show pt z ∈ v.chart '' closure half
    rw [e2]; exact image_mono subset_union_left hz
  · apply image_injective.2 OnePoint.coe_injective
    show pt '' _ = pt '' _
    rw [← P612.frontier_pt_compact hc, e, e2, ← P612.rootChart_loop hp F.sub, ← (P612.rootChart p.2 hp).image_frontier]
    congr 1
    have h1 : (loopInterior L ∪ L.trace)ᶜ = outer L := by
      ext z
      have hu : z ∈ loopInterior L ∪ outer L ↔ z ∉ L.trace := by rw [T.union]; rfl
      have hd : ¬ (z ∈ loopInterior L ∧ z ∈ outer L) := fun hz => T.disj.le_bot hz
      have hb : z ∈ outer L → z ∉ L.trace := fun hb ht => T.symm.disjA.le_bot ⟨hb, ht⟩
      simp only [mem_union, mem_compl_iff] at hu ⊢
      tauto
    rw [← frontier_compl, h1, T.symm.frontierA]

end CriticalFK.P1054
#print axioms CriticalFK.P1054.First.hole_geometry
