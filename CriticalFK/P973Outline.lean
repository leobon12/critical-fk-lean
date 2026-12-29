import CriticalFK.P930Plan

/-! A component-geometric outline for the shared-child fork comparison. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P973
open S05 S07

/-- The geometric facts about one successful raw child used by the outline.
The component is nonempty by `P112.comp_ne`. -/
structure RawChildGeometry (d : MarkedD) (g : Geometry)
    (a : PinchDisk S05.D) : Prop where
  component : IsComp (complementAt d g a.time) (a.chart '' IGBlueprint.D)
  before : ∀ s < a.time, a.chart '' IGBlueprint.D ⊆ targetComponent d g s
  off_target : Disjoint (a.chart '' IGBlueprint.D) (targetComponent d g a.time)
  no_collar : ¬ targetCollar (a.chart '' IGBlueprint.D) d.2

/-- Equal reference birth times are handled by the supplied uniqueness. A later
shared child is in the reference target at the fork. If its other birth is later
than the other fork time, it also lies in the disjoint fork child. Otherwise
component maximality puts the whole reference target inside the shared child,
giving the forbidden own-target collar. -/
theorem Gap2_outline
    (H : ∀ (d : MarkedD) (g : Geometry), P112.Marks d → P100.Fair g →
      ∀ n a, rawCut 2 d g n = some a → RawChildGeometry d g a) :
    CriticalFK.P930.Gap2 := by
  intro d e g h hd he hg hh huniq k f t hf n a m b ha hb hba
  have hA := H d g hd hg n a ha
  have hB := H e h he hh m b hb
  have hF := H d g hd hg k f hf.1
  rcases lt_trichotomy a.time f.time with hlt | heq | hgt
  · exact hlt
  · exfalso
    have hnk : n = k := huniq n k a f ha hf.1 heq
    subst n
    have haf : a = f := Option.some.inj (ha.symm.trans hf.1)
    have hbU : b.chart '' IGBlueprint.D = targetComponent e h t := by
      rw [hba, haf, hf.2.2]
    apply hB.no_collar
    rw [hbU]
    exact (P112.target_spec he hh.1 t).2
  · exfalso
    have hWT := hA.before f.time hgt
    obtain ⟨z, hz⟩ := P112.comp_ne hA.component
    by_cases hbt : t < b.time
    · have hWU : a.chart '' IGBlueprint.D ⊆ f.chart '' IGBlueprint.D := by
        rw [← hba, hf.2.2]
        exact hB.before t hbt
      exact disjoint_left.1 hF.off_target (hWU hz) (hWT hz)
    · have hT := (P112.target_spec hd hg.1 f.time).1
      have hsub : targetComponent d g f.time ⊆ complementAt e h b.time := by
        have hsub := P112.comp_sub hT
        change targetComponent d g f.time ⊆ complementAt d g f.time at hsub
        rw [hf.2.1] at hsub
        exact hsub.trans
          (sdiff_subset_sdiff_right (image_mono (Icc_subset_Icc_right (le_of_not_gt hbt))))
      have hzB : z ∈ b.chart '' IGBlueprint.D := hba.symm ▸ hz
      have hTB := P112.comp_max hB.component (P112.comp_conn hT) hsub (hWT hz) hzB
      apply hA.no_collar
      apply P474.targetCollar_mono (hTB.trans (subset_of_eq hba))
      exact (P112.target_spec hd hg.1 f.time).2

end CriticalFK.P973
