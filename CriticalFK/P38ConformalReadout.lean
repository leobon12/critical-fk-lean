import CriticalFK.P38ConformalEquiv
import CriticalFK.P38CollectionAction
import CriticalFK.P38S43Assembly

/-! Conformal transport of the complete nested readout and its law.
The field pullback and the permutation of all tree vertices are explicit. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal
open scoped Classical

namespace CriticalFK.P38
open ST3

theorem conformal_readout {U V : Window}
    (f : Sphere ≃ₜ Sphere)
    (hf : IsUniformization f (onSphere U) (onSphere V)) {c : ℝ} {k : Fld V}
    (hk : ∀ t, ActiveNode V c k t →
      ConformalCompatible (conformal_localCoord hf)
        (nodeState V c k t).1 (nodeState V c k t).2
        (restrictField (nodeState V c k t).1 k))
    {Γ : LoopCollection}
    (hΓ : S43.IsNestedReadout U c (distPullback (conformal_localCoord hf) k) Γ) :
    S43.IsNestedReadout V c k (mapCollection f Γ) := by
  obtain ⟨⟨e, he⟩, hs⟩ := s43_readout_iff.1 hΓ
  obtain ⟨d, hd⟩ := mapCollection_spec f Γ
  let q := conformalTreeEquiv (conformal_localCoord hf) hk
  apply s43_readout_iff.2
  refine ⟨⟨q.symm.trans (e.trans d), ?_⟩, ?_⟩
  · intro s
    change (occurrenceLoop (d (e (q.symm s)))).trace = _
    rw [hd, loop_map_trace, he]
    simpa only [q, Equiv.apply_symm_apply] using
      conformalTreeEquiv_boundary f hf hk (q.symm s)
  · intro i
    have hi := hd (d.symm i)
    rw [d.apply_symm_apply] at hi
    rw [hi]
    exact loop_map_simple f (hs _)

theorem s43_nestedDisk_conformal (h : S43.U6_1a)
    (U V : Window) (hU : S43.BoundedDisk U) (hV : S43.BoundedDisk V)
    (f : Sphere ≃ₜ Sphere) (hf : IsUniformization f (onSphere U) (onSphere V))
    (ν : ProbabilityMeasure LoopCollection) (hν : S43.IsNestedCLE4In (onSphere U) ν) :
    S43.IsNestedCLE4In (onSphere V) (ν.map (mapCollection f)) := by
  obtain ⟨F, hF, heF, hrF⟩ := s43_disk_witness hν
  let p := distPullback (conformal_localCoord hf)
  have hp : Measurable p := measurable_distPullback (conformal_localCoord hf)
  have heP : (gffLaw V (fun _ => 0)).map p = gffLaw U (fun _ => 0) :=
    gff_map_distPullback_const (LQGMetric.zbAdmissible_of_isBounded hU.2)
      (LQGMetric.zbAdmissible_of_isBounded hV.2) (conformal_localCoord hf) 0
  have hF' : AEMeasurable F ((gffLaw V (fun _ => 0)).map p) := by
    rw [heP]
    exact hF
  have hG : AEMeasurable (F ∘ p) (gffLaw V (fun _ => 0)) := hF'.comp_measurable hp
  have heG : (gffLaw V (fun _ => 0)).map (F ∘ p) = (ν : Measure LoopCollection) := by
    rw [← hF'.map_map_of_aemeasurable hp.aemeasurable, heP, heF]
  have hm := (mapCollection_continuous f).measurable
  refine ⟨V, hV, rfl, mapCollection f ∘ (F ∘ p), hm.comp_aemeasurable hG, ?_, ?_⟩
  · change (gffLaw V (fun _ => 0)).map (mapCollection f ∘ (F ∘ p)) =
      (ν : Measure LoopCollection).map (mapCollection f)
    rw [← hm.aemeasurable.map_map_of_aemeasurable hG, heG]
  · have hrF' : ∀ᵐ j ∂(gffLaw V (fun _ => 0)).map p,
        S43.IsNestedReadout U 0 j (F j) ∧ (F j).IsSimpleDisjoint := by
      rw [heP]
      exact hrF
    filter_upwards [ae_of_ae_map hp.aemeasurable hrF',
      s43_ae_node_conformalCompatible h hU hV f hf 0] with k hkr hkc
    exact ⟨conformal_readout f hf hkc hkr.1, mapCollection_simple_disjoint f hkr.2⟩

theorem s43_nestedDisk_of_geometry (h : S43.U6_1a)
    (hg : ∀ U : Window, S43.BoundedDisk U →
      ∀ᵐ k ∂gffLaw U (fun _ => 0), NestingGeometry U 0 k) : S43.NestedDisk :=
  ⟨fun U hU => s43_disk_exists_unique_of_geometry h hU (hg U hU),
    s43_nestedDisk_conformal h⟩

#print axioms conformal_readout
#print axioms s43_nestedDisk_conformal
#print axioms s43_nestedDisk_of_geometry

end CriticalFK.P38
