import CriticalFK.P471DenseCuts
import CriticalFK.P471MixSource
import MoT.S15O3F

/-! Dense contacts give late positive cuts under every mixture of splits. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P471
open S05 S44 P230

theorem late_congr {d : MarkedD} {g g' : Geometry}
    (hf : g'.full = g.full) (he : g'.excursion = g.excursion)
    (H : Late d g) : Late d g' := by
  intro s
  obtain ⟨n, ⟨c, hc, hp⟩, ht⟩ := H s
  obtain ⟨c', hc', hcc⟩ := P155.rel_some (P155.g_cut hf he n) hc
  refine ⟨n, ⟨c', hc', hcc.pos.trans hp⟩, ?_⟩
  unfold rawT
  rw [P155.g_birth hf]
  exact ht

theorem mixed_late (hcrit : S44.CritMap_exists) (hdense : S44.Q13_dense)
    {ρ : Measure (ℝ × ℝ)} (hρ : SplitLaw ρ) :
    ∀ᵐ p ∂cutMix ρ, Late p.1 p.2 := by
  have := mixedField_probability hρ
  have := P155.marked_standard
  have hmarks : ∀ᵐ w ∂mixedField ρ, P112.Marks w.1 :=
    Measure.quasiMeasurePreserving_fst.ae (markedMix_marks hρ)
  have hfield : ∀ᵐ w ∂mixedField ρ, IsTour w.2 (crit w.2) ∧
      ∀ u v : ℝ≥0, u < v → ∃ n, Met w.2 n ∧ contact w.2 n ∈ Ioo u v :=
    Measure.quasiMeasurePreserving_snd.ae
      (((crit_spec hcrit).2.2).and hdense)
  have hR : ∀ᵐ w ∂mixedField ρ, Late (fieldSample w).1 (fieldSample w).2 := by
    filter_upwards [hmarks, hfield] with w hm hf
    exact late_of_dense hf.1 (steady_crit w.2).2.1 hm hf.2
  rw [← mixedField_map hρ]
  exact P155.push measurable_fieldSample.aemeasurable hR
    (ae_of_all _ fun w => ⟨(steady_crit w.2).1, half_crit w.2⟩)
    (fun _ _ _ hf he h => late_congr hf he h)

theorem cutLaw_late (hcrit : S44.CritMap_exists) (hdense : S44.Q13_dense)
    {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) :
    ∀ᵐ p ∂cutLaw z, Late p.1 p.2 := by
  simpa only [S44.cutMix_dirac] using mixed_late hcrit hdense (S44.splitLaw_dirac hz)

#print axioms cutLaw_late
end CriticalFK.P471
