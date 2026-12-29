import MoT.Pf.S18_N7m
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-! P106: sets given by "there is a time" or "for all times" up to null sets; an infimum of times. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal
namespace CriticalFK.P106

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]

theorem null_exists {E : X → ℝ≥0 → Prop} (hE : MeasurableSet {p : X × ℝ≥0 | E p.1 p.2}) :
    NullMeasurableSet {x | ∃ s, E x s} μ := MoT.Pf.S18_N7m.nullMeasurableSet_proj μ hE

theorem null_forall {E : X → ℝ≥0 → Prop} (hE : MeasurableSet {p : X × ℝ≥0 | E p.1 p.2}) :
    NullMeasurableSet {x | ∀ s, E x s} μ := by
  have h := (null_exists μ (E := fun x s => ¬ E x s) hE.compl).compl
  convert h using 1
  ext x; simp

/-- The first time in a measurable set of times. -/
theorem aemeasurable_sInf {E : X → ℝ≥0 → Prop} (hE : MeasurableSet {p : X × ℝ≥0 | E p.1 p.2}) :
    AEMeasurable (fun x => sInf {s | E x s}) μ := by
  have h : NullMeasurable (fun x => sInf {s | E x s}) μ := by
    refine @measurable_of_Iio ℝ≥0 (NullMeasurableSpace X μ) _ _ _ _ _ _ _ _ fun c => ?_
    show NullMeasurableSet ((fun x => sInf {s | E x s}) ⁻¹' Iio c) μ
    have h1 := null_exists μ hE
    have h2 := null_exists μ (E := fun x s => E x s ∧ s < c)
      (hE.inter (measurable_snd measurableSet_Iio))
    by_cases hc : c = 0
    · subst hc
      convert (MeasurableSet.empty (α := X)).nullMeasurableSet (μ := μ) using 1
      ext x; simp
    · have e : (fun x => sInf {s | E x s}) ⁻¹' Iio c =
          {x | ∃ s, E x s ∧ s < c} ∪ {x | ∃ s, E x s}ᶜ := by
        ext x
        by_cases hx : ∃ s, E x s
        · simp only [mem_preimage, mem_Iio, mem_union, mem_ofPred_eq, mem_compl_iff, hx, not_true,
            or_false]
          exact csInf_lt_iff (OrderBot.bddBelow _) hx
        · simp only [mem_preimage, mem_Iio, mem_union, mem_ofPred_eq, mem_compl_iff, hx, not_false_iff,
            or_true, iff_true]
          have : {s | E x s} = ∅ := eq_empty_of_forall_notMem fun s hs => hx ⟨s, hs⟩
          rw [this, NNReal.sInf_empty]
          exact pos_iff_ne_zero.2 hc
      rw [e]
      exact h2.union h1.compl
  exact h.aemeasurable

end CriticalFK.P106
