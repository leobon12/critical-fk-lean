import CriticalFK.P471DenseCuts
import CriticalFK.P471MixSource
import MoT.S15O3F

/-! The quantum clock returns to the terminal raw time of each positive loop. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P471
open S05 S44

def ClockReturns (p : S07.CutSample) : Prop :=
  ∀ j ch, rawCut 2 p.1 p.2 j = some ch → ch.positive = true →
    completeAt 2 p.1 p.2 (quantumClock 2 p.1 p.2 ch.time).toNNReal = ch.time

theorem ClockReturns.congr {d : MarkedD} {g g' : Geometry}
    (hf : g'.full = g.full) (he : g'.excursion = g.excursion)
    (H : ClockReturns (d, g)) : ClockReturns (d, g') := by
  intro j ch hj hp
  obtain ⟨c, hc, L⟩ := P155.rel_symm_some (P155.g_cut hf he j) hj
  have h := H j c hc (L.pos ▸ hp)
  change completeAt 2 d g' (quantumClock 2 d g' ch.time).toNNReal = ch.time
  unfold completeAt at h ⊢
  rw [P155.g_clock hf he, L.time]
  exact h

theorem ClockReturns.empty (d : MarkedD) : ClockReturns (d, emptyGeometry) := by
  intro j ch hj hp
  obtain ⟨-, -, rfl⟩ := P100.raw_iff.1 hj
  have h : isPositiveBirth emptyGeometry _ := of_decide_eq_true hp
  simpa [isPositiveBirth, emptyGeometry] using h

theorem mixedField_snd {ρ : Measure (ℝ × ℝ)} (hρ : SplitLaw ρ) :
    (mixedField ρ).map Prod.snd = zeroLaw := by
  have := markedMix_probability hρ
  simp only [mixedField, Measure.map_snd_prod, measure_univ, one_smul]

theorem mixedField_fst (ρ : Measure (ℝ × ℝ)) :
    (mixedField ρ).map Prod.fst = markedMix ρ := by
  simp only [mixedField, Measure.map_fst_prod, measure_univ, one_smul]

theorem Q17_return_of (hclock : S44.Q17_clock) (hdense : S44.Q13_dense) : S44.Q17_return := by
  intro ρ hρ
  have := mixedField_probability hρ
  have := P155.marked_standard
  have hclock' := hclock ρ hρ
  rw [← mixedField_map hρ] at hclock'
  have hc := ae_of_ae_map measurable_fieldSample.aemeasurable hclock'
  have hm := markedMix_marks hρ
  rw [← mixedField_fst ρ] at hm
  have hm' := ae_of_ae_map measurable_fst.aemeasurable hm
  have hR : ∀ᵐ w ∂mixedField ρ, ClockReturns (fieldSample w) := by
    by_cases H : ∃ G, IsCritMap G
    · have hF : ∀ᵐ h ∂zeroLaw, IsTour h (crit h) ∧
          ∀ u v : ℝ≥0, u < v → ∃ n, Met h n ∧ contact h n ∈ Ioo u v := by
        filter_upwards [(crit_spec H).2.2, hdense]
          with h hT hD using ⟨hT, hD⟩
      rw [← mixedField_snd hρ] at hF
      filter_upwards [hc, hm', ae_of_ae_map measurable_snd.aemeasurable hF]
        with w hc hm hF
      exact fun j ch hj hp => return_of_dense hF.1 (steady_crit w.2).2.1 hm hF.2
        hc.2.2.1 hc.2.2.2 hj hp
    · exact ae_of_all _ fun w => by
        change ClockReturns (w.1, crit w.2)
        rw [S44.crit, dite_eq_right H]
        exact ClockReturns.empty w.1
  rw [← mixedField_map hρ]
  exact P155.push measurable_fieldSample.aemeasurable hR
    (ae_of_all _ fun w => ⟨(steady_crit w.2).1, half_crit w.2⟩)
    (fun _ _ _ hf he h => ClockReturns.congr hf he h)

#print axioms Q17_return_of
end CriticalFK.P471
