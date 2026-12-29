import CriticalFK.P474ListClocks
import CriticalFK.P474RandomCuts
import CriticalFK.P474StrictClock

/-! Quantum-time trunk agreement strictly before a common surviving time. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P474
open S07

theorem collar_of_unseparated {γ : ℝ} {d : S05.MarkedD} {g : S05.Geometry}
    (hd : P112.Marks d) (hg : P100.Fair g) {y : ℂ} {t : ℝ≥0}
    (hu : Unseparated (cutReadout γ (d, g)) y t) :
    S05.targetCollar (S05.targetComponent d g (S05.completeAt γ d g t)) y := by
  obtain ⟨post, hp, hu⟩ := hu
  have hc := (P103.remaining_spec hp).2
  rw [hc] at hu
  have hT := P112.target_spec hd hg.1 (S05.completeAt γ d g t)
  have hη : ‖P103.pathTo d hg.1 (S05.completeAt γ d g t) 0‖ = 1 := by
    change ‖S05.parentTrace d g ((0 : ℝ≥0) * S05.completeAt γ d g t)‖ = 1
    simpa only [zero_mul] using P112.trace_zero hd hg.1 hg.2
  have hC := P112.comp_chart (P103.pathTo d hg.1 (S05.completeAt γ d g t)) hη
    (by simpa only [P103.range_pathTo, S05.complementAt] using hT.1)
  exact hC.bij.image_eq ▸ hu

theorem list_regular (htr : S44.Q13_transport)
    {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) (c : ℝ)
    (μ : Measure (ℕ → ℝ)) [IsProbabilityMeasure μ]
    (hu : ∀ᵐ u ∂μ, ∀ n, u n ∈ Ioo (0 : ℝ) 1) :
    ∀ᵐ w ∂μ.prod (signedInputLaw z c), ∀ i,
      P112.Marks (freshMarked w.2.1.1 (w.1 i)) ∧
      P100.Fair (S44.geo c w.2.1.1.2 (listTargets (w.1, w.2.1) i) w.2.2) := by
  have := marked_prob hz
  have := field_prob c
  let ν := μ.prod (S05.J 2 z)
  have hg := list_marks_good hz μ hu
  have hr := random_geo_list_regular htr ν c (X := listSource) (Y := listTargets)
    measurable_listSource measurable_listTargets hg
  have H : ∀ᵐ w ∂ν.prod (S44.levelLaw c), ∀ i,
      P112.Marks (freshMarked w.1.2.1 (w.1.1 i)) ∧
      P100.Fair (S44.geo c w.1.2.1.2 (listTargets w.1 i) w.2) := by
    filter_upwards [hr, Measure.quasiMeasurePreserving_fst.ae hg] with w hw hm
    exact fun i => ⟨hm i, (hw i).1⟩
  exact ((measurePreserving_prodAssoc μ (S05.J 2 z) (S44.levelLaw c)).symm
    MeasurableEquiv.prodAssoc).quasiMeasurePreserving.ae H

/-- The strict-before portion of the trunk clause of `R_lists`.
The closed endpoint, length increments, and child clauses are separate. -/
theorem list_trunks_before (ht : S44.Q13_target) (htr : S44.Q13_transport)
    (hm : S44.P5_3_mixed) {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) (c : ℝ)
    (μ : Measure (ℕ → ℝ)) [IsProbabilityMeasure μ]
    (hu : ∀ᵐ u ∂μ, ∀ n, u n ∈ Ioo (0 : ℝ) 1) :
    ∀ᵐ w ∂μ.prod (signedInputLaw z c), ∀ i j,
      let b := S44.branchInField (freshMarked w.2.1.1 (w.1 i)) c w.2.2
      let d := S44.branchInField (freshMarked w.2.1.1 (w.1 j)) c w.2.2
      ∀ H : ℝ≥0, (H : ℝ≥0∞) < b.exploration.lifetime →
        Unseparated b d.parent.target H →
        ∀ t < H, b.exploration.geometry.trunk t = d.exploration.geometry.trunk t := by
  filter_upwards [clock_on_random_list ht htr hz c μ hu,
    good_on_random_list htr hm hz c μ hu, list_regular htr hz c μ hu]
    with w hw hgood hreg
  intro i j
  dsimp only
  intro H hH hU t htH
  have hcollar := collar_of_unseparated (hreg i).1 (hreg i).2 hU
  obtain ⟨_, _, φ, _, hp⟩ := hw i j _ hcollar
  exact hp.trunk_before 2 (hgood i).2.2.2.2.2 htH hH le_rfl

end CriticalFK.P474
