import CriticalFK.P02CertifiedRule
import Mathlib.Topology.Compactness.SigmaCompact

/-! Covering by certified rational disks is a Borel event. Compact exhaustion
reduces the apparent quantifier over points to countably many finite covers. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P02

theorem measurableSet_activeDisk {C : PatchTests}
    (hC : ∀ U, MeasurableSet (C U)) (U : Window) (r : RationalDisk) :
    MeasurableSet {η : Fld U | ActiveDisk C η r} := by
  by_cases hp : 0 < r.2.2
  · by_cases hs : Metric.closedBall (diskCenter r) (r.2.2 : ℝ) ⊆ (U : Set ℂ)
    · simp only [ActiveDisk, hp, hs, true_and]
      exact (hC (diskWindow r)).preimage
        (IGBlueprint.Lib.N2_3R.measurable_restrictField
          (show diskWindow r ≤ U from Metric.ball_subset_closedBall.trans hs))
    · simp [ActiveDisk, hs]
  · simp [ActiveDisk, hp]

theorem hasCertifiedCover_iff_finite {C : PatchTests} (U : Window) (η : Fld U)
    [SigmaCompactSpace U] : HasCertifiedCover C U η ↔
      ∀ n : ℕ, ∃ s : Finset RationalDisk,
        (∀ r ∈ s, ActiveDisk C η r) ∧ compactCovering U n ⊆
          ⋃ r ∈ s, {x : U | (x : ℂ) ∈ (diskWindow r : Set ℂ)} := by
  constructor
  · intro h n
    let I := {r : RationalDisk // ActiveDisk C η r}
    have hc : compactCovering U n ⊆
        ⋃ r : I, {x : U | (x : ℂ) ∈ (diskWindow r.1 : Set ℂ)} := by
      intro x _
      obtain ⟨r, hr, hx⟩ := h x
      exact mem_iUnion.mpr ⟨⟨r, hr⟩, hx⟩
    obtain ⟨s, hs⟩ := (isCompact_compactCovering U n).elim_finite_subcover
      (fun r : I => {x : U | (x : ℂ) ∈ (diskWindow r.1 : Set ℂ)})
      (fun r => (diskWindow r.1).isOpen.preimage continuous_subtype_val) hc
    refine ⟨s.image Subtype.val, ?_, ?_⟩
    · intro r hr
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hr
      exact q.2
    · intro x hx
      obtain ⟨r, hr, hx⟩ := mem_iUnion₂.mp (hs hx)
      exact mem_iUnion₂.mpr ⟨r.1, Finset.mem_image.mpr ⟨r, hr, rfl⟩, hx⟩
  · intro h x
    obtain ⟨n, hn⟩ := exists_mem_compactCovering x
    obtain ⟨s, hs, hc⟩ := h n
    obtain ⟨r, hr, hx⟩ := mem_iUnion₂.mp (hc hn)
    exact ⟨r, hs r hr, hx⟩

theorem measurableSet_hasCertifiedCover {C : PatchTests}
    (hC : ∀ U, MeasurableSet (C U)) (U : Window) :
    MeasurableSet {η : Fld U | HasCertifiedCover C U η} := by
  letI : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  simp_rw [hasCertifiedCover_iff_finite U]
  simp only [setOf_forall, setOf_exists, setOf_and]
  refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun s =>
    MeasurableSet.inter ?_ ?_
  · exact MeasurableSet.iInter fun r => MeasurableSet.iInter fun _ => measurableSet_activeDisk hC U r
  · by_cases hc : compactCovering U n ⊆
        ⋃ r ∈ s, {x : U | (x : ℂ) ∈ (diskWindow r : Set ℂ)}
    · simp only [hc, setOf_true]
      exact MeasurableSet.univ
    · simp only [hc, setOf_false]
      exact MeasurableSet.empty

end CriticalFK.P02
