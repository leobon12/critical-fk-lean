import CriticalFK.P1330Blocks
import Mathlib.MeasureTheory.Measure.TightNormed

noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace CriticalFK.P1330
open I01 P1297

/-- Eventual uniform tails for a real readout of a sequence of laws. The
cutoff may depend on the error, and finitely many initial laws are omitted. -/
def ScalarTails {X : Type} [MeasurableSpace X]
    (μ : ℕ → Measure X) (f : ℕ → X → ℝ) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ,
    ∀ᶠ j in atTop, μ j {x | R < |f j x|} ≤ ε

theorem scalarTails_zero {X : Type} [MeasurableSpace X] (μ : ℕ → Measure X) :
    ScalarTails μ (fun _ _ => 0) := by
  intro ε _
  exact ⟨0, Eventually.of_forall fun _ => by simp⟩

/-- Eventual tail estimates imply tightness, including all initial finite laws. -/
theorem tight_map_of_tails {X : Type} [MeasurableSpace X]
    (μ : ℕ → Measure X) [∀ j, IsFiniteMeasure (μ j)]
    (f : ℕ → X → ℝ) (hf : ∀ j, Measurable (f j)) (ht : ScalarTails μ f) :
    IsTightMeasureSet (range fun j => (μ j).map (f j)) := by
  apply isTightMeasureSet_range_of_tendsto_limsup_measure_norm_gt
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  obtain ⟨R, hR⟩ := ht ε hε
  refine ⟨R, fun r hr => limsup_le_of_le ?_ ?_⟩
  · isBoundedDefault
  · filter_upwards [hR] with j hj
    rw [Measure.map_apply (hf j) (measurableSet_lt measurable_const measurable_norm)]
    exact (measure_mono fun x hx => lt_of_le_of_lt hr hx).trans hj

/-- The tail formulation does not demand more than tightness of the real laws. -/
theorem scalarTails_of_tight_map {X : Type} [MeasurableSpace X]
    (μ : ℕ → Measure X) (f : ℕ → X → ℝ) (hf : ∀ j, Measurable (f j))
    (ht : IsTightMeasureSet (range fun j => (μ j).map (f j))) : ScalarTails μ f := by
  have h := tendsto_measure_norm_gt_of_isTightMeasureSet ht
  rw [ENNReal.tendsto_atTop_zero] at h
  intro ε hε
  obtain ⟨R, hR⟩ := h ε hε
  have hh := hR R le_rfl
  simp only [iSup_range, iSup_le_iff] at hh
  refine ⟨R, Eventually.of_forall fun j => ?_⟩
  have hj := hh j
  rw [Measure.map_apply (hf j) (measurableSet_lt measurable_const measurable_norm)] at hj
  exact hj

/-- Countable arrays are tight once their individual real coordinates are tight. -/
theorem tight_array_of_tails {X : Type} [MeasurableSpace X]
    (μ : ℕ → Measure X) [∀ j, IsFiniteMeasure (μ j)]
    (f : ℕ → X → ℕ → ℝ) (hf : ∀ j, Measurable (f j))
    (ht : ∀ i, ScalarTails μ (fun j x => f j x i)) :
    IsTightMeasureSet (range fun j => (μ j).map (f j)) := by
  apply InteractingSLE.Prokhorov.isTightMeasureSet_pi
  intro i
  rw [← range_comp]
  simp only [Function.comp_def, Measure.map_map (measurable_pi_apply i) (hf _)]
  exact tight_map_of_tails μ _
    (fun j => (measurable_pi_apply i).comp (hf j)) (ht i)

/-- A scalar projection independent of the auxiliary seeds has its raw-key law.
All map compositions use their measurable maps, including the Borel readers. -/
theorem scalarRecord_raw_projection {E : Type} [MeasurableSpace E]
    (hB : I01.BlockReadoutBorel) (c : FiniteChartCode) (P : ℝ)
    (r : (b : Fin c.blocks) → LocalReading c b) (hr : ∀ b, Measurable (r b))
    (f : ScalarRecord c → E) (hf : Measurable f) (g : RawChartKey c → E)
    (heq : ∀ z, f (scalarRecord c (recordOf c P r z)) = g z.1) :
    (scalarRecordLaw c P r).map f = (completedReferenceLaw c P).map g := by
  have := completedReference_probability c P
  have := P562.blockSeedsLaw_probability
  unfold scalarRecordLaw completedRecordLaw
  rw [Measure.map_map hf (scalarRecord_continuous c).measurable,
    Measure.map_map (hf.comp (scalarRecord_continuous c).measurable)
      (P562.recordOf_measurable hB c P r hr)]
  have he : (f ∘ scalarRecord c) ∘ recordOf c P r = g ∘ Prod.fst := by
    funext z
    exact heq z
  rw [he, ← Measure.map_map (measurable_of_countable g) measurable_fst,
    Measure.map_fst_prod, measure_univ, one_smul]

theorem scalarRecord_firsts (hB : I01.BlockReadoutBorel)
    (c : FiniteChartCode) (P : ℝ)
    (r : (b : Fin c.blocks) → LocalReading c b) (hr : ∀ b, Measurable (r b)) :
    (scalarRecordLaw c P r).map (fun e => e.1.1.1) =
      (completedReferenceLaw c P).map (fun k => (keyScales c P k).1) :=
  scalarRecord_raw_projection hB c P r hr _
    (measurable_fst.comp (measurable_fst.comp measurable_fst)) _ (fun _ => rfl)

theorem scalarRecord_durations (hB : I01.BlockReadoutBorel)
    (c : FiniteChartCode) (P : ℝ)
    (r : (b : Fin c.blocks) → LocalReading c b) (hr : ∀ b, Measurable (r b)) :
    (scalarRecordLaw c P r).map (fun e => e.1.1.2) =
      (completedReferenceLaw c P).map (fun k => (keyScales c P k).2.1) :=
  scalarRecord_raw_projection hB c P r hr _
    (measurable_snd.comp (measurable_fst.comp measurable_fst)) _ (fun _ => rfl)

theorem scalarRecord_nuisance (hB : I01.BlockReadoutBorel)
    (c : FiniteChartCode) (P : ℝ)
    (r : (b : Fin c.blocks) → LocalReading c b) (hr : ∀ b, Measurable (r b)) :
    (scalarRecordLaw c P r).map (fun e => e.1.2) =
      (completedReferenceLaw c P).map (keyNuisance c P) :=
  scalarRecord_raw_projection hB c P r hr _
    (measurable_snd.comp measurable_fst) _ (fun _ => rfl)

end CriticalFK.P1330
