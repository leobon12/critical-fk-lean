import CriticalFK.P493NearOff
import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving

/-! R0 applied to countably many fillings and a variable selected jump. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P493
open S48

variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω]

theorem nullMeasurable_variable_nearOff (μ : Measure X) (T : TreeSpace Ω)
    (hT : IsDiskTree T) (g : X → Ω) (hg : Measurable g) (hl : μ.map g = T.law)
    (D : X → S08.Filling) (hD : Measurable D) (j : X → ℕ) (hj : Measurable j)
    {ε : ℝ} (hε : 0 < ε) :
    NullMeasurableSet {x | NearOff ε (T.map (g x) (j x) '' Metric.closedBall 0 1)
      (D x) (T.disk (g x))} μ := by
  have hq : Measure.QuasiMeasurePreserving g μ T.law := ⟨hg, by rw [hl]⟩
  have hm (C : S08.Filling) (i : ℕ) : NullMeasurableSet
      ({x | D x = C ∧ j x = i} ∩
        {x | NearOff ε (T.map (g x) i '' Metric.closedBall 0 1) C (T.disk (g x))}) μ :=
    ((hD (measurableSet_singleton C)).inter
      (hj (measurableSet_singleton i))).nullMeasurableSet.inter
      ((NearOffMeasurable_of Ω T hT i ε hε C).preimage hq)
  convert NullMeasurableSet.iUnion (fun C => NullMeasurableSet.iUnion (hm C)) using 1
  ext x
  simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
  constructor
  · intro h
    exact ⟨D x, j x, ⟨rfl, rfl⟩, h⟩
  · rintro ⟨C, i, ⟨rfl, rfl⟩, h⟩
    exact h

theorem nullMeasurable_bad_fillings (μ : Measure X) (T : TreeSpace Ω)
    (hT : IsDiskTree T) (g : X → Ω) (hg : Measurable g) (hl : μ.map g = T.law)
    (fill : X → S08.Filling → S08.Filling) (hf : ∀ C, Measurable fun x => fill x C)
    (j : X → ℕ) (hj : Measurable j) (accept : X → S08.Filling → Prop)
    (ha : ∀ C, MeasurableSet {x | accept x C}) {ε : ℝ} (hε : 0 < ε) :
    NullMeasurableSet {x | ∃ C, accept x C ∧
      ¬ NearOff ε (T.map (g x) (j x) '' Metric.closedBall 0 1)
        (fill x C) (T.disk (g x))} μ := by
  have hm (C : S08.Filling) := (ha C).nullMeasurableSet.inter
    (nullMeasurable_variable_nearOff μ T hT g hg hl (fun x => fill x C) (hf C) j hj hε).compl
  convert NullMeasurableSet.iUnion hm using 1
  ext x
  simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_compl_iff]

/-- The measurable hull retains the probability and excludes every bad filling. -/
theorem measurable_bad_fillings_hull (μ : Measure X) (T : TreeSpace Ω)
    (hT : IsDiskTree T) (g : X → Ω) (hg : Measurable g) (hl : μ.map g = T.law)
    (fill : X → S08.Filling → S08.Filling) (hf : ∀ C, Measurable fun x => fill x C)
    (j : X → ℕ) (hj : Measurable j) (accept : X → S08.Filling → Prop)
    (ha : ∀ C, MeasurableSet {x | accept x C}) {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Set X, MeasurableSet U ∧
      U =ᵐ[μ] {x | ∃ C, accept x C ∧
        ¬ NearOff ε (T.map (g x) (j x) '' Metric.closedBall 0 1)
          (fill x C) (T.disk (g x))} ∧
      ∀ x, x ∉ U → ∀ C, accept x C →
        NearOff ε (T.map (g x) (j x) '' Metric.closedBall 0 1) (fill x C) (T.disk (g x)) := by
  let B := {x | ∃ C, accept x C ∧
    ¬ NearOff ε (T.map (g x) (j x) '' Metric.closedBall 0 1) (fill x C) (T.disk (g x))}
  have hB := nullMeasurable_bad_fillings μ T hT g hg hl fill hf j hj accept ha hε
  refine ⟨toMeasurable μ B, measurableSet_toMeasurable μ B, hB.toMeasurable_ae_eq, ?_⟩
  intro x hx C hC
  by_contra hn
  exact hx (subset_toMeasurable μ B ⟨C, hC, hn⟩)

#print axioms measurable_bad_fillings_hull
end CriticalFK.P493
