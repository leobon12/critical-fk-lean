import CriticalFK.P02AtlasMetric
import CriticalFK.P02PatchGeometry
import CriticalFK.P02CertifiedRule

/-! The certified disk family is an open metric atlas. Its finite-chain distance
has the full local geometry whenever those disks cover the window. -/
noncomputable section
open Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P02

variable {R : MetricRule} {C : PatchTests} (hC : PatchCertificates R C)

def certifiedAtlas (U : Window) (η : Fld U) : Atlas.Data U where
  Index := {r : RationalDisk // ActiveDisk C η r}
  window r := diskWindow r.1
  sub r := Metric.ball_subset_closedBall.trans r.2.2.1
  distance r := R (diskWindow r.1) (restrictField (diskWindow r.1) η)
  regular r := (hC.geometry _ _ r.2.2.2).local_length
  compatible r s := regularPatch_germs
    (Metric.ball_subset_closedBall.trans r.2.2.1)
    (Metric.ball_subset_closedBall.trans s.2.2.1) η
    (hC.geometry _ _ r.2.2.2) (hC.geometry _ _ s.2.2.2)

theorem certified_chain_le_chart (U : Window) (η : Fld U)
    (r : (certifiedAtlas hC U η).Index) (x y : diskWindow r.1) :
    chainDistance (certifiedRule R C) η
      ((certifiedAtlas hC U η).inclusion r x) ((certifiedAtlas hC U η).inclusion r y) ≤
        R (diskWindow r.1) (restrictField (diskWindow r.1) η) (x, y) := by
  apply P46.chainDistance_le_step
  refine ⟨r.1, r.2.1, r.2.2.1, x, y, rfl, rfl, ?_⟩
  simp only [certifiedRule, if_pos r.2.2.2]

theorem certified_chain_potentials (U : Window) (η : Fld U) :
    (certifiedAtlas hC U η).DominatesPotentials (chainDistance (certifiedRule R C) η) := by
  intro φ hφ x y
  rw [← tsub_le_iff_left]
  apply P46.le_chainDistance (certifiedRule R C) η (fun x y => φ y - φ x)
  · exact fun x => tsub_self _
  · intro u v w
    simpa only [add_comm] using
      (tsub_le_tsub_add_tsub : φ w - φ u ≤ (φ w - φ v) + (φ v - φ u))
  · intro u v a ha
    obtain ⟨r, hr, hc, u', v', hu, hv, rfl⟩ := ha
    by_cases ht : restrictField (diskWindow r) η ∈ C (diskWindow r)
    · let r' : (certifiedAtlas hC U η).Index := ⟨r, hr, hc, ht⟩
      have he := hφ r' u' v'
      have heu : (certifiedAtlas hC U η).inclusion r' u' = u := Subtype.ext hu
      have hev : (certifiedAtlas hC U η).inclusion r' v' = v := Subtype.ext hv
      rw [heu, hev] at he
      change φ v ≤ φ u + R (diskWindow r) (restrictField (diskWindow r) η) (u', v') at he
      simpa only [certifiedRule, if_pos ht] using tsub_le_iff_left.mpr he
    · simp only [certifiedRule, if_neg ht, ContinuousMap.const_apply, le_top]

include hC in
theorem certified_chain_geometry (U : Window) (η : Fld U) (hcover : HasCertifiedCover C U η) :
    ∃ d : Distance U,
      (∀ x y, d (x, y) = chainDistance (certifiedRule R C) η x y) ∧ IsLocalLengthMetric d := by
  apply (certifiedAtlas hC U η).metric_of_potentials
    (chainDistance (certifiedRule R C) η)
    (P46.chainDistance_self _ _) (P46.chainDistance_triangle _ _)
    (certified_chain_potentials hC U η) (certified_chain_le_chart hC U η)
  intro x
  obtain ⟨r, hr, hx⟩ := hcover x
  exact ⟨⟨r, hr⟩, hx⟩

include hC in
theorem continuous_certified_chain (U : Window) (η : Fld U) (hcover : HasCertifiedCover C U η) :
    Continuous (fun p : U × U => chainDistance (certifiedRule R C) η p.1 p.2) := by
  obtain ⟨d, he, _⟩ := certified_chain_geometry hC U η hcover
  have hh : (fun p : U × U => chainDistance (certifiedRule R C) η p.1 p.2) = d :=
    funext fun p => (he p.1 p.2).symm
  rw [hh]
  exact d.continuous

end CriticalFK.P02
