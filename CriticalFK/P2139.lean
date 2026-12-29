import CriticalFK.P2139Cap
import CriticalFK.P2046Plan
import CriticalFK.P1164Area

/-! P2139: `P2046.Gap2`. The cap of a disk of a block, with the localized tape and the mode of its entry, shows the same balls as the map. Almost surely
only for two reasons: the target lists visit every slot, and the start bit is `false`. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2139
open I01 P1856 P2046

/-- The target lists of all sizes visit every slot. -/
theorem visits_ae (C : Case) : ∀ᵐ s ∂allChartMeasure C.x.primary C.c, ∀ j, P1190.Visits (C.scene j s).real.sample.2.1.2 := by
  have hp := P599.marked_of_surface C.kind C.x C.blocks.1
  refine charts_ae C ?_
  have : SFinite mosaicMarkLaw := by
    have : IsProbabilityMeasure seedsLaw := P657.seeds_probability
    unfold mosaicMarkLaw; infer_instance
  refine Measure.quasiMeasurePreserving_fst.ae (p := fun ω => ∀ j, P1190.Visits (C.x.primary.finite j ω).2.1.2) (ae_all_iff.2 fun j => ?_)
  have key : Measurable (C.x.primary.finite j) ∧ (C.x.primary.law.map (C.x.primary.finite j)).map P562.palmTape ≪ seedsLaw := by
    rcases (P1469.extraction_of hp).1 with h | ⟨n, h⟩
    · refine ⟨(h.2.1 j).2.1, ?_⟩
      rw [(h.2.1 j).2.2]
      exact P562.pairLaw_tape_ac _
    · refine ⟨(h.2.2.1 j).1, ?_⟩
      rw [(h.2.2.1 j).2]
      have hs : 0 < C.x.primary.scale j := by
        rw [h.2.1]
        exact lt_of_lt_of_le two_pos (le_max_left (2 : ℝ) _)
      exact ((P1164.exact_ac_pair (n j) hs).map P562.palmTape_measurable).trans (P562.pairLaw_tape_ac _)
  exact ae_of_ae_map key.1.aemeasurable (ae_of_ae_map P562.palmTape_measurable.aemeasurable (key.2.ae_le P1291.visits_ae))

/-- **`P2046.Gap2`.** -/
theorem Gap2_of : CriticalFK.P2046.Gap2 := by
  intro hB C e
  filter_upwards [visits_ae C, bit_ae hB C, fit_ae C] with s hv hb hF
  filter_upwards [hF] with j hj d hd hp J hJ h α B
  obtain ⟨hg, hc⟩ := block_entry (hb j) hj.2 hd hp
  exact copies_of hg (hv j) hc hp hJ h α B

end CriticalFK.P2139
#print axioms CriticalFK.P2139.Gap2_of
