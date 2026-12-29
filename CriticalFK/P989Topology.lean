import CriticalFK.P989Outline
import CriticalFK.P613Order
import MoT.S25FL11B
import IGBlueprint.Lib.N46_1LoopJordan
import IGBlueprint.Lib.N20_0ExteriorBoundary

/-! Simple loops cannot be shared by the closures of disjoint chart domains. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint MoT
open scoped Classical
namespace CriticalFK.P989
open P25 ST3
open IGBlueprint.Lib

theorem gd_open {f : SphereMap} (hf : Gd f) : IsOpen (f '' half) := by
  rw [hf.pt_V]
  exact OnePoint.isOpenMap_coe _ hf.V_open

theorem gd_jordan {f : SphereMap} (hf : Gd f) : JordanDisk (f '' half) := by
  apply S25FL11.jordan_of_chart _ hf.inj
  refine ⟨⟨HydroBdry.isRegion_half', ⟨gd_open hf,
    HydroBdry.isRegion_half'.2.image f (hf.cont.mono subset_closure)⟩,
    ⟨mapsTo_image _ _, hf.inj.mono subset_closure, surjOn_image _ _⟩,
    hf.cont.mono subset_closure, ?_⟩, hf.cont⟩
  intro z hz _
  have hz' : z ∈ H := OnePoint.coe_injective.mem_set_image.1 hz
  exact hf.diff.differentiableAt (QuantumZipper.isOpen_H.mem_nhds hz')

theorem loop_isLoop {K : Loop} (hs : K.IsSimple) (hp : pole ∉ K.trace) :
    N46_1.IsLoop K.trace := by
  obtain ⟨γ, hc, hi, he⟩ := P39.planeTrace_jordan hs hp
  refine ⟨pt ∘ γ, OnePoint.continuous_coe.comp_continuousOn hc,
    OnePoint.coe_injective.injOn.comp hi (mapsTo_univ _ _), ?_⟩
  rw [image_comp, he]
  apply Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    exact hz
  · intro z hz
    cases z using OnePoint.rec with
    | infty => exact (hp hz).elim
    | coe z => exact ⟨z, hz, rfl⟩

theorem gd_eq_inner {f : SphereMap} (hf : Gd f) {K : Loop}
    (hs : K.IsSimple) (hp : pole ∉ K.trace)
    (he : K.trace = frontier (f '' half)) : f '' half = loopInterior K := by
  have hfinite : pole ∉ closure (f '' half) := by
    rw [closure_eq_self_union_frontier, ← he]
    rintro (h | h)
    · exact OnePoint.infty_notMem_image_coe (hf.pt_V ▸ h)
    · exact hp h
  have hb : Bornology.IsBounded (V f) :=
    N46_1.bounded_of_pole (hf.pt_V ▸ hfinite)
  let W : Window := ⟨V f, hf.V_open⟩
  have hsub : f '' half ⊆ loopInterior K := by
    rw [hf.pt_V]
    exact P613.window_subset_inner (W := W) hb (by
      change K.trace = frontier (pt '' V f)
      rw [← hf.pt_V]
      exact he)
  obtain ⟨z, hz⟩ := (HydroBdry.isRegion_half'.2.image f
    (hf.cont.mono subset_closure)).nonempty
  have hcomp : f '' half = connectedComponentIn K.traceᶜ z :=
    N20_0.component_eq_of_frontier (gd_open hf)
      (HydroBdry.isRegion_half'.2.image f (hf.cont.mono subset_closure)).isPreconnected
      hz (fun y hy ht => hsub hy (Or.inl ht)) he.symm.subset
  have hpre : IsPreconnected (loopInterior K) := by
    rw [← P39.inside_eq_loopInterior hs hp]
    exact (InteractingSLE.WangWu.isPreconnected_jordanIn
      (P39.planeTrace_jordan hs hp)).image _ OnePoint.continuous_coe.continuousOn
  apply hsub.antisymm
  rw [hcomp]
  exact hpre.subset_connectedComponentIn (hsub hz) (fun y hy ht => hy (Or.inl ht))

theorem overlap_of : Overlap := by
  intro f g K hf hg hs hH hKf hKg hd
  have hp : pole ∉ K.trace := fun h => OnePoint.infty_notMem_image_coe (hH h)
  have hloop := loop_isLoop hs hp
  have hbf : K.trace = frontier (f '' half) :=
    N46_1.loop_sub _ _ hloop (N46_1.disk_rim _ (gd_jordan hf)).2 (by
      rw [(gd_open hf).frontier_eq]
      exact fun z hz => ⟨hKf hz, fun hfz =>
        disjoint_left.1 (hd.closure_right (gd_open hf)) hfz (hKg hz)⟩)
  have hbg : K.trace = frontier (g '' half) :=
    N46_1.loop_sub _ _ hloop (N46_1.disk_rim _ (gd_jordan hg)).2 (by
      rw [(gd_open hg).frontier_eq]
      exact fun z hz => ⟨hKg hz, fun hgz =>
        disjoint_left.1 (hd.closure_left (gd_open hg)) (hKf hz) hgz⟩)
  have he : f '' half = g '' half :=
    (gd_eq_inner hf hs hp hbf).trans (gd_eq_inner hg hs hp hbg).symm
  obtain ⟨z, hz⟩ := (HydroBdry.isRegion_half'.2.image f
    (hf.cont.mono subset_closure)).nonempty
  exact disjoint_left.1 hd hz (he ▸ hz)

end CriticalFK.P989

#print axioms CriticalFK.P989.overlap_of
