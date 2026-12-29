import CriticalFK.P474TameSides
import Mathlib.Topology.Sequences

/-! Continuity flags of jointly Borel paths, read on the sample space. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Classical
namespace CriticalFK.P474

theorem nullMeasurableSet_continuous {X : Type} [MeasurableSpace X]
    {Y : Type} [PseudoMetricSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure X) [SFinite μ] {F : X → ℝ≥0 → Y}
    (hF : Measurable (Function.uncurry F)) :
    NullMeasurableSet {x | Continuous (F x)} μ := by
  let T := ℝ≥0 × (ℕ → ℝ≥0)
  have h1 : MeasurableSet {p : X × T | Tendsto p.2.2 atTop (𝓝 p.2.1)} :=
    measurableSet_tendsto_fun
      (fun n => (measurable_pi_apply n).comp measurable_snd.snd) measurable_snd.fst
  have h2 : MeasurableSet {p : X × T |
      Tendsto (fun n => F p.1 (p.2.2 n)) atTop (𝓝 (F p.1 p.2.1))} :=
    measurableSet_tendsto_fun
      (fun n => hF.comp (measurable_fst.prodMk
        ((measurable_pi_apply n).comp measurable_snd.snd)))
      (hF.comp (measurable_fst.prodMk measurable_snd.fst))
  have hn := (MoT.Pf.S18_N7m.nullMeasurableSet_proj μ (h1.inter h2.compl)).compl
  convert hn using 1
  ext x
  simp only [mem_setOf_eq, mem_compl_iff]
  rw [continuous_iff_seqContinuous]
  constructor
  · intro h ⟨p, hp, hn⟩
    exact hn (h hp)
  · intro h a t ha
    by_contra hn
    exact h ⟨(t, a), ha, hn⟩

theorem continuityFlag_aemeasurable {X : Type} [MeasurableSpace X]
    {Y : Type} [PseudoMetricSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure X) [SFinite μ] {F : X → ℝ≥0 → Y}
    (hF : Measurable (Function.uncurry F)) :
    AEMeasurable (fun x => decide (Continuous (F x))) μ :=
  decide_aemeasurable (nullMeasurableSet_continuous μ hF)

end CriticalFK.P474
