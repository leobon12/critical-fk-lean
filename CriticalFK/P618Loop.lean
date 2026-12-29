import CriticalFK.P618Green
import CriticalFK.P38S43Readout
import CriticalFK.P170Maps

/-! P618: a simple loop along the boundary of a bounded disk has this disk as interior, and its conformal radius. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric TopologicalSpace IGBlueprint
open MoT.S05M2 (cpt IsNorm Disky)
open InteractingSLE.WangWu

namespace CriticalFK.P618
open ST3 (Loop loopInterior)

theorem lcr_congr {U V : Window} (h : cpt U 0 = cpt V 0) (h0 : (0 : ℂ) ∈ points U) : lcr U = lcr V := by
  have hV : (0 : ℂ) ∈ points V := by
    have := MoT.S05M2.mem_cpt h0
    rw [h] at this
    exact MoT.S05M2.cpt_sub _ _ this
  have e1 : IsNorm U 0 = IsNorm V 0 := by unfold IsNorm; rw [h]
  have e2 : Disky U 0 ↔ Disky V 0 := by unfold Disky; rw [h]; simp [h0, hV]
  have : MoT.S05M2.rmap U 0 = MoT.S05M2.rmap V 0 := by
    unfold MoT.S05M2.rmap
    by_cases hD : Disky V 0
    · simp only [e2.2 hD, hD, if_true, e1]
    · simp only [mt e2.1 hD, hD, if_false]
  unfold lcr; rw [this]

/-- A bounded connected open set is the component of the complement of its boundary. -/
theorem component_of_frontier {W : Set ℂ} (hW : IsOpen W) (hc : IsPreconnected W) {z : ℂ} (hz : z ∈ W) :
    connectedComponentIn (frontier W)ᶜ z = W := by
  have hd : W ⊆ (frontier W)ᶜ := fun x hx h => (hW.frontier_eq ▸ h).2 hx
  refine Subset.antisymm ?_ (hc.subset_connectedComponentIn hz hd)
  have h1 := (isPreconnected_connectedComponentIn (F := (frontier W)ᶜ) (x := z)).subset_or_subset hW
    isClosed_closure.isOpen_compl (disjoint_left.2 fun x hx h => h (subset_closure hx)) (fun x hx => by
      have := connectedComponentIn_subset _ _ hx
      by_cases h : x ∈ closure W
      · left; by_contra hn; exact this (hW.frontier_eq ▸ ⟨h, hn⟩)
      · exact Or.inr h)
  rcases h1 with h | h
  · exact h
  · exact absurd (subset_closure hz) (h (mem_connectedComponentIn (hd hz)))

section
variable {L : Loop} (hL : L.IsSimple) {W : Window} (hb : Bornology.IsBounded (points W))
  (hc : IsConnected (points W)) (ht : L.trace = frontier (onSphere W))
include hb ht

theorem infty_notMem : OnePoint.infty ∉ L.trace := by
  rw [ht, P38.frontier_onSphere_of_bounded hb]
  rintro ⟨z, -, hz⟩
  exact OnePoint.coe_ne_infty _ hz

theorem planeTrace_eq : P39.planeTrace L = frontier (points W) := by
  unfold P39.planeTrace
  rw [ht, P38.frontier_onSphere_of_bounded hb]
  exact preimage_image_eq _ OnePoint.coe_injective

include hL hc
theorem loopInterior_eq : loopInterior L = onSphere W := by
  have hJ := P39.planeTrace_jordan hL (infty_notMem hb ht)
  rw [← P39.inside_eq_loopInterior hL (infty_notMem hb ht)]
  have hp := planeTrace_eq hb ht
  obtain ⟨z, hz⟩ := hc.nonempty
  have hC := component_of_frontier (W := points W) W.isOpen hc.isPreconnected hz
  have hzJ : z ∉ frontier (points W) := fun h => ((show IsOpen (points W) from W.isOpen).frontier_eq ▸ h).2 hz
  have h1 : z ∈ jordanIn (P39.planeTrace L) := by
    rw [hp]; exact ⟨hzJ, by rw [hC]; exact hb⟩
  have h2 : jordanIn (P39.planeTrace L) = points W := by
    refine Subset.antisymm ?_ ?_
    · rw [← hC, ← hp]
      exact (isPreconnected_jordanIn hJ).subset_connectedComponentIn h1 (jordanIn_subset_compl _)
    · intro w hw
      rw [hp]
      refine ⟨fun h => ((show IsOpen (points W) from W.isOpen).frontier_eq ▸ h).2 hw, ?_⟩
      rw [component_of_frontier (W := points W) W.isOpen hc.isPreconnected hw]; exact hb
  rw [h2]; rfl

theorem surroundsZero_iff : S08.surroundsZero L ↔ (0 : ℂ) ∈ points W := by
  unfold S08.surroundsZero
  rw [loopInterior_eq hL hb hc ht]
  exact ⟨fun ⟨z, hz, e⟩ => OnePoint.coe_injective e ▸ hz, fun h => ⟨0, h, rfl⟩⟩

theorem logRadius_eq (h0 : (0 : ℂ) ∈ points W) : S08.logRadius L = lcr W := by
  unfold S08.logRadius
  rw [P39.s08_conformalRadius_eq hL (infty_notMem hb ht) ((surroundsZero_iff hL hb hc ht).2 h0)]
  have hp : points (P39.complementWindow L) = (frontier (points W))ᶜ := by
    rw [← planeTrace_eq hb ht]; rfl
  have h0' : (0 : ℂ) ∈ points (P39.complementWindow L) := by
    rw [hp]; exact fun h => ((show IsOpen (points W) from W.isOpen).frontier_eq ▸ h).2 h0
  refine lcr_congr (U := P39.complementWindow L) ?_ h0'
  refine Opens.ext ?_
  show connectedComponentIn (points (P39.complementWindow L)) 0 = connectedComponentIn (points W) 0
  rw [hp, component_of_frontier (W := points W) W.isOpen hc.isPreconnected h0]
  exact ((connectedComponentIn_subset _ _).antisymm
    (hc.isPreconnected.subset_connectedComponentIn h0 subset_rfl)).symm

end
#print axioms logRadius_eq
end CriticalFK.P618
