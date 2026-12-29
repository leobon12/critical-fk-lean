import CriticalFK.P704Core
import CriticalFK.P705Paint

/-! P704. State, loops and height (`Core`); the auxiliary field tells nothing about the profiles beyond X (`given_fieldInput`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P704
open I01

/-- State and loops in the chart, and the height. -/
abbrev Core := (ST2.State × ST3.LoopCollection) × ℝ

def coreData {Ω : Type} [MeasurableSpace Ω] (g : ReadChart) (x : RawSurfaceData Ω) (ω : Ω) : Core :=
  (gaugeTarget g (x.sphere ω).1,x.height ω)

theorem kernel_markov (hf : FieldInputMeasurable) {Ω : Type} [MeasurableSpace Ω] {κ : SurfaceKind} {x : RawSurfaceData Ω}
    (hx : IsSurface κ x) {g : ReadChart} (hg : g ≠ .finite) : IsMarkovKernel fieldCompanionKernel := by
  by_cases h : ∃ K, FieldCompanionKernelSpec K
  · rw [fieldCompanionKernel, dite_eq_left h]; exact h.choose_spec.1
  · have h1 := (hf κ Ω x hx g hg).1.measure_univ
    have h2 : surfaceLaw g x = 0 := by
      have : (fun ω => (fieldCompanionKernel (gaugeTarget g (x.sphere ω).1)).map (Prod.mk ω)) = fun _ => 0 := by
        funext ω; rw [fieldCompanionKernel, dite_eq_right h]; simp
      rw [surfaceLaw, plainSurfaceLaw, this]; simp
    rw [h2] at h1
    simp at h1

private theorem extra_of_eq {Ω V W Z : Type*} [MeasurableSpace Ω] [MeasurableSpace V] [MeasurableSpace W]
    [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z] (μ : Measure Ω) [IsFiniteMeasure μ]
    {z : Ω → Z} {v : Ω → V} (hz : AEMeasurable z μ) (hv : AEMeasurable v μ)
    (K : Kernel V W) [IsMarkovKernel K] (M : Kernel Ω W) [IsMarkovKernel M] (hM : ∀ᵐ ω ∂μ, M ω = K (v ω))
    (ν : Measure (Ω × W)) [IsFiniteMeasure ν] (hν : ν = μ ⊗ₘ M) :
    ∀ᵐ s ∂ν, condDistrib (fun s : Ω × W => z s.1) (fun s : Ω × W => (v s.1, s.2)) ν (v s.1, s.2) =
      condDistrib z v μ (v s.1) := by
  subst hν
  exact condDistrib_extra μ hz hv K M hM

/-- The auxiliary field and its walls carry no information about the profiles beyond the embedded input. -/
theorem given_fieldInput (hf : FieldInputMeasurable) {Ω : Type} [MeasurableSpace Ω] {κ : SurfaceKind}
    {x : RawSurfaceData Ω} (hx : IsSurface κ x) {g : ReadChart} (hg : g ≠ .finite) [IsFiniteMeasure x.primary.law]
    [IsFiniteMeasure (surfaceLaw g x)] {Z : Type*} [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z] {z : Ω → Z}
    (hz : Measurable z) :
    ∀ᵐ s ∂surfaceLaw g x, condDistrib (fun s : Ω × S10.WallSample => z s.1) (fieldInput x) (surfaceLaw g x)
      (fieldInput x s) = condDistrib z (surfaceInput x) x.primary.law (surfaceInput x s.1) := by
  have := kernel_markov hf hx hg
  have hX := (P589.SurfaceInputMeasurable_of κ Ω x hx).2
  have hx' := (P589.surface_core κ x hx).2.2.1
  exact extra_of_eq x.primary.law hz.aemeasurable hX
    ((P705.paintedKernel g).comap (fun v : SurfaceInput => v.2.1.1) (by fun_prop))
    ((P705.paintedKernel g).comap x.sphere hx') (Eventually.of_forall fun ω => rfl) (surfaceLaw g x)
    (P705.surfaceLaw_painted g x hx')

theorem restrictProfiles_measurable (K : Set ℂ) : Measurable (restrictProfiles K) := by
  unfold restrictProfiles; fun_prop

end CriticalFK.P704
