import CriticalFK.P562Records
import CriticalFK.I01DefsPrimaryExtraction
import CriticalFK.P191MarkedBundle
import Mathlib.MeasureTheory.Measure.Prod

noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace CriticalFK.P562
open I01

def palmTape (x : PalmSample) : Seeds := x.2.1.2

theorem palmTape_measurable : Measurable palmTape := by
  apply P191.measurable_sigma_out
  intro k
  exact measurable_snd.comp measurable_fst

theorem palmSource_tape_ac : palmSource.map palmTape ≪ seedsLaw := by
  haveI : IsProbabilityMeasure seedLaw := ⟨by simp [seedLaw]⟩
  haveI : IsProbabilityMeasure seedsLaw := by unfold seedsLaw; infer_instance
  rw [palmSource, Measure.map_sum]
  apply Measure.absolutelyContinuous_sum_left
  intro k
  rw [Measure.map_map palmTape_measurable (P191.measurable_sigma_in k)]
  exact ((Measure.quasiMeasurePreserving_snd (μ := ST1.sampleMeasure (ST4.size k)) (ν := seedsLaw)).comp
    (Measure.quasiMeasurePreserving_fst (μ := finiteLaw k) (ν := Measure.count))).absolutelyContinuous
  exact palmTape_measurable.aemeasurable

theorem pairLaw_tape_ac (P : ℝ) : (pairLaw P).map palmTape ≪ seedsLaw := by
  have h : pairLaw P ≪ palmSource :=
    (withDensity_absolutelyContinuous palmSource (palmWeight P)).smul_left _
  exact (h.map palmTape_measurable).trans palmSource_tape_ac

theorem stageTape_measurable {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    (h : IsMarkedPrimaryExtraction p) (j : ℕ) :
    Measurable (fun z : Ω × MosaicMarks => palmTape (p.finite j z.1)) :=
  (palmTape_measurable.comp (h.1.2.1 j).2.1).comp measurable_fst

/-- Restricting to a chart preserves domination of the one original tape.
The raw chart may depend on that tape; independence after conditioning is unnecessary. -/
theorem stageTape_ac {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    (h : IsMarkedPrimaryExtraction p) (c : FiniteChartCode) (bound j : ℕ) :
    (finiteChartMeasure p c bound j).map
      (fun z => palmTape (p.finite j z.1)) ≪ seedsLaw := by
  haveI : IsProbabilityMeasure seedLaw := ⟨by simp [seedLaw]⟩
  haveI : IsProbabilityMeasure seedsLaw := by unfold seedsLaw; infer_instance
  haveI : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  have hf := (h.1.2.1 j).2.1
  have hstage : p.law.map (fun ω => palmTape (p.finite j ω)) ≪ seedsLaw := by
    change p.law.map (palmTape ∘ p.finite j) ≪ seedsLaw
    rw [← Measure.map_map palmTape_measurable hf, (h.1.2.1 j).2.2]
    exact pairLaw_tape_ac _
  have hprod : (p.law.prod mosaicMarkLaw).map
      (fun z => palmTape (p.finite j z.1)) ≪ seedsLaw := by
    have hm := (palmTape_measurable.comp hf)
    have hq := (Measure.quasiMeasurePreserving_fst (μ := p.law) (ν := mosaicMarkLaw)).absolutelyContinuous.map hm
    rw [Measure.map_map hm measurable_fst] at hq
    exact hq.trans hstage
  exact ((Measure.absolutelyContinuous_restrict (μ := p.law.prod mosaicMarkLaw)
    (s := finiteChartEvent p c bound j)).map (stageTape_measurable p h j)).trans hprod

end CriticalFK.P562
