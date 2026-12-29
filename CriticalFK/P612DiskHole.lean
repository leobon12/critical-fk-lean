import CriticalFK.P612RootChart
import CriticalFK.P612Hole
import CriticalFK.P615Chart

/-! P612: identify the physical compact hole in the interior-mark chart. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric IGBlueprint MoT
namespace CriticalFK.P612
open S49 ST3

theorem rootChart_mem_half {w : ℂ} (hw : w ∈ H) (z : Sph) :
    rootChart w hw z ∈ half ↔ z ∈ disc := by
  rw [← rootChart_disc hw]
  exact (rootChart w hw).injective.mem_set_image

theorem rootChart_loop {w : ℂ} (hw : w ∈ H) {L : Loop}
    (hsub : L.trace ⊆ pt '' points pWin) :
    rootChart w hw '' L.trace = pt '' (rootH w '' flat L.trace) := by
  ext z
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨u, hu, rfl⟩ := hsub hv
    have hu' : ‖u‖ < 1 := ((P615.points_ringWin 0) ▸ hu).2
    rw [rootChart_pt hw hu']
    exact mem_image_of_mem pt (mem_image_of_mem (rootH w) hv)
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    have hu' : ‖u‖ < 1 := by
      obtain ⟨v, hv, he⟩ := hsub hu
      have hev := OnePoint.coe_injective he
      rw [hev, P615.points_ringWin] at hv
      exact hv.2
    exact ⟨pt u, hu, rootChart_pt hw hu'⟩

theorem rootChart_hole {w : ℂ} {K : Set ℂ} {L : Loop}
    (hc : IsCompact K) (hs : K ⊆ H) (hw : w ∈ interior K)
    (hL : L.IsSimple) (hsub : L.trace ⊆ pt '' points pWin) (h0 : S08.surroundsZero L)
    (hfr : rootH w '' flat L.trace = frontier K) :
    (rootChart w (hs (interior_subset hw))) ⁻¹' (pt '' K) = (outer L)ᶜ := by
  let hwH : w ∈ H := hs (interior_subset hw)
  let F := rootChart w hwH
  have hp : pole ∉ L.trace := by
    intro hh
    obtain ⟨z, _, he⟩ := hsub hh
    exact OnePoint.coe_ne_infty z he
  have HT := twoSides_loop hL hp
  have hf : frontier (F ⁻¹' (pt '' K)) = L.trace := by
    rw [← F.preimage_frontier, frontier_pt_compact hc,
      ← hfr, ← rootChart_loop hwH hsub]
    exact preimage_image_eq _ F.injective
  have hclosed : IsClosed (F ⁻¹' (pt '' K)) :=
    (hc.image OnePoint.continuous_coe).isClosed.preimage F.continuous
  have h0i : pt 0 ∈ interior (F ⁻¹' (pt '' K)) := by
    apply preimage_interior_subset_interior_preimage F.continuous
    change F (pt 0) ∈ interior (pt '' K)
    rw [show F (pt 0) = pt w from rootChart_zero hwH]
    exact OnePoint.isOpenMap_coe.image_interior_subset K ⟨w, hw, rfl⟩
  have hpo : pole ∈ outer L := mem_connectedComponentIn hp
  have hpn : pole ∉ F ⁻¹' (pt '' K) := by
    rintro ⟨z, hz, he⟩
    have hh : F pole ∈ half := he ▸ Lib.N6_6.pt_mem_half (hs hz)
    have hh' := (rootChart_mem_half hwH pole).1 hh
    obtain ⟨v, _, hv⟩ := hh'
    exact OnePoint.coe_ne_infty v hv
  have he := closed_hole_of_twoSides HT hclosed hf ⟨pt 0, h0, h0i⟩ ⟨pole, hpo, hpn⟩
  rw [he, HT.closureA]
  ext z
  have hu : z ∈ loopInterior L ∪ outer L ↔ z ∉ L.trace := by rw [HT.union]; rfl
  have hd : ¬ (z ∈ loopInterior L ∧ z ∈ outer L) := fun hz => HT.disj.le_bot hz
  have hb : z ∈ outer L → z ∉ L.trace := fun hb ht => HT.symm.disjA.le_bot ⟨hb, ht⟩
  simp only [mem_union, mem_compl_iff] at hu ⊢
  tauto

end CriticalFK.P612
