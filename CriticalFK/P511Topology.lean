import CriticalFK.P511Symmetry
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! The topology used for joint tangent laws and continuous symmetry transfer. -/
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ENNReal Classical
namespace CriticalFK.P511

def tangentCoordinates (w : S20.TangentRecord) :=
  (w.windows, w.offsets, w.oscillation)

lemma tangentCoordinates_inducing : IsInducing tangentCoordinates := ⟨rfl⟩

lemma tangentCoordinates_injective : Function.Injective tangentCoordinates := by
  rintro ⟨w,o,s⟩ ⟨w',o',s'⟩ h
  simpa [tangentCoordinates] using h

instance tangent_pseudoMetrizable : PseudoMetrizableSpace S20.TangentRecord :=
  tangentCoordinates_inducing.pseudoMetrizableSpace

instance tangent_secondCountable : SecondCountableTopology S20.TangentRecord :=
  tangentCoordinates_inducing.secondCountableTopology

instance tangent_t2 : T2Space S20.TangentRecord :=
  (show IsEmbedding tangentCoordinates from
    ⟨tangentCoordinates_inducing, tangentCoordinates_injective⟩).t2Space

lemma weak_map {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : ℕ → Measure X} {ν : Measure X} (h : S03.WeakLimit μ ν)
    {g : X → Y} (hg : Continuous g) :
    S03.WeakLimit (fun n => (μ n).map g) (ν.map g) := by
  haveI : ∀ n, IsFiniteMeasure (μ n) := h.1
  haveI : IsFiniteMeasure ν := h.2.1
  refine ⟨fun n => inferInstance, inferInstance, fun f => ?_⟩
  simpa only [integral_map hg.measurable.aemeasurable f.continuous.aestronglyMeasurable,
    BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk] using
    h.2.2 (f.compContinuous ⟨g, hg⟩)

lemma weak_unique {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [HasOuterApproxClosed X] {μ : ℕ → Measure X} {ν ρ : Measure X}
    (hν : S03.WeakLimit μ ν) (hρ : S03.WeakLimit μ ρ) : ν = ρ := by
  haveI := hν.2.1
  haveI := hρ.2.1
  exact ext_of_forall_integral_eq_of_IsFiniteMeasure fun f =>
    tendsto_nhds_unique (hν.2.2 f) (hρ.2.2 f)

lemma weak_invariant {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [HasOuterApproxClosed X] {μ : ℕ → Measure X} {ν : Measure X}
    (h : S03.WeakLimit μ ν) {g : X → X} (hg : Continuous g)
    (hi : ∀ n, (μ n).map g = μ n) : ν.map g = ν := by
  have hm := weak_map h hg
  simp only [hi] at hm
  exact weak_unique hm h

/-- Every joint extraction retains the full permutation symmetry of the actual
ordered bad-address lift. This does not assert independence of the coordinates. -/
theorem mainTangent_permute (c : S20.ScaleParameters) (buffers : S19.Buffers)
    (s : ℕ → S20.LargeParameters) (interval φ : ℕ → ℕ)
    (μ : Measure (I01.MainTangentArray c.moment))
    (h : I01.IsMainTangentExtraction c buffers s interval φ μ)
    (e : Equiv.Perm (Fin c.moment)) :
    μ.map (fun w h a => w h (e a)) = μ := by
  apply weak_invariant h.2.2
  · exact continuous_pi fun h => continuous_pi fun a =>
      (continuous_apply (e a)).comp (continuous_apply h)
  · intro n
    exact mainShiftLaw_permute c buffers s interval (φ n) e

/-- Equal marginals at every shift, obtained by exchanging two labels in the
actual tuple before passing to its joint weak limit. -/
theorem mainTangent_marginals (c : S20.ScaleParameters) (buffers : S19.Buffers)
    (s : ℕ → S20.LargeParameters) (interval φ : ℕ → ℕ)
    (μ : Measure (I01.MainTangentArray c.moment))
    (h : I01.IsMainTangentExtraction c buffers s interval φ μ)
    (k : ℤ) (a a' : Fin c.moment) :
    I01.mainTangentLaw μ k a = I01.mainTangentLaw μ k a' := by
  have hp := mainTangent_permute c buffers s interval φ μ h (Equiv.swap a a')
  have hm : Measurable (fun w : I01.MainTangentArray c.moment =>
      fun h i => w h (Equiv.swap a a' i)) :=
    Measurable.of_eval fun h => Measurable.of_eval fun i =>
      (measurable_pi_apply _).comp (measurable_pi_apply h)
  have hv : Measurable (fun w : I01.MainTangentArray c.moment => w k a) :=
    (measurable_pi_apply _).comp (measurable_pi_apply k)
  have hh := congrArg (fun ν => ν.map (fun w : I01.MainTangentArray c.moment => w k a)) hp
  rw [Measure.map_map hv hm] at hh
  simpa [I01.mainTangentLaw, Function.comp_def] using hh.symm

end CriticalFK.P511
