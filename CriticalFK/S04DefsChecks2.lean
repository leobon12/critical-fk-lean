import CriticalFK.S04DefsChecks

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal Classical
namespace CriticalFK.S04

example {Ω T : Type*} [MeasurableSpace Ω] (P : Measure Ω) (l : Filter T)
    (Y : Ω → ℝ) : InProbability P l (fun _ => Y) Y := by
  intro ε hε
  simpa only [sub_self, abs_zero, not_lt.mpr (le_of_lt hε), Set.setOf_false,
    measure_empty] using (tendsto_const_nhds : Tendsto (fun _ : T => (0:ℝ≥0∞)) l (𝓝 0))

example {E : Type*} [TopologicalSpace E] [MeasurableSpace E] (D : Set E) :
    LocalFiniteOn D (0 : Measure E) := by
  exact ⟨by simp, fun K _ _ => by simp⟩

/-- The measurable-limit selector's specification is inhabited on an
actual nonempty law class: the constant zero family has the zero limit. -/
theorem zero_limit_spec : LimitSpec (univ : Set ℝ) (fun _ : Measure ℝ => True)
    (fun _ _ => (0 : Measure ℝ)) (fun _ => 0) := by
  refine ⟨measurable_const, fun P hP _ => ⟨?_, ?_⟩⟩
  · exact ae_of_all _ (fun _ => ⟨by simp, fun K _ _ => by simp⟩)
  · intro f hf hc hs ε hε
    simpa [not_lt.mpr (le_of_lt hε)] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0:ℝ≥0∞)) (𝓝[<] (2:ℝ)) (𝓝 0))

example {F E : Type*} [MeasurableSpace F] [MeasurableSpace E] [TopologicalSpace E]
    (D : Set E) (laws : Measure F → Prop) (M : ℝ → F → Measure E)
    (H : ¬∃ N, LimitSpec D laws M N) : probabilityLimit D laws M = fun _ => 0 := by
  simp [probabilityLimit, H]

theorem finiteVersion_eq {E : Type*} [MeasurableSpace E] (μ : Measure E)
    [h : IsFiniteMeasure μ] : (finiteVersion μ : Measure E) = μ := by
  have he : finiteVersion μ = (⟨μ, h⟩ : FiniteMeasure E) := by
    unfold finiteVersion
    exact dite_eq_left h
  rw [he]
  rfl

example {T E : Type*} [MeasurableSpace E] [TopologicalSpace E]
    (P : Measure E) (l : Filter T) : WeakLaw l (fun _ => P) P := fun _ => tendsto_const_nhds

example (γ : ℝ) (ω : StripNoise) : perimeterPower γ ω =
    (stripBoundaryBelow γ (stripShape γ ω) univ) ^ exponent γ := rfl
example (γ : ℝ) : perimeterMoment γ = ∫⁻ ω, perimeterPower γ ω ∂stripNoiseLaw := rfl
example (γ : ℝ) : diskTilt γ = stripNoiseLaw.withDensity
    (fun ω => perimeterPower γ ω / perimeterMoment γ) := rfl
example (ω : StripNoise) : shapePerimeter 1 ω = initialPerimeter 1 ω := by
  simp [shapePerimeter, initialPerimeter, stripLengthInitial]
example (x t : ℝ) : 0 ≤ averageVariance t x := by
  unfold averageVariance
  exact integral_nonneg fun _ => sq_nonneg _
example {y z : ℝ} (h : y ≤ z) : barrier y ⊆ barrier z := by
  intro H hH n hn x hx
  exact (hH n hn x hx).trans (by linarith)
example (a b : ℝ) (h : b < a) : slab a b = ∅ := by
  ext z
  simp only [slab, mem_setOf_eq, mem_empty_iff_false, iff_false]
  intro hz
  linarith [hz.1, hz.2.1]
example (γ : ℝ) (h : DiskField) (H : ¬∃ ν : Measure ℂ,
    automorphismLaw.map (fun g => reconstructedBoundary γ g h) = Measure.dirac ν) :
    intrinsicDiskBoundary γ h = 0 := by simp [intrinsicDiskBoundary, intrinsicBoundary, H]
example : diskAreaLaw 1 0 = 0 := by
  rw [diskAreaLaw_one]
  simp [CriticalFK.S03.inverseExponentialLaw, CriticalFK.S03.d]
example : ¬CircleLength (0 : Measure ℂ) 0 := by
  intro h
  have hp := h.2.2.2 univ isOpen_univ ⟨1, by norm_num [boundaryCircle]⟩
  simpa using hp

end CriticalFK.S04
