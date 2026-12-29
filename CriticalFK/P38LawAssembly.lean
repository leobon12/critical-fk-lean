import CriticalFK.P38Matching
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! Probability assembly for measurable loop readouts. These lemmas keep the
coupling, measurability, stabilization, and equivariance inputs explicit. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical

namespace CriticalFK.P38

theorem law_tendsto_of_ae_tendsto {Ω X : Type*}
    [MeasurableSpace Ω] [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (P : ProbabilityMeasure Ω) (F : ℕ → Ω → X) (G : Ω → X)
    (hF : ∀ n, Measurable (F n)) (hG : Measurable G)
    (hlim : ∀ᵐ ω ∂(P : Measure Ω), Tendsto (fun n => F n ω) atTop (𝓝 (G ω))) :
    Tendsto (fun n => P.map (F n)) atTop (𝓝 (P.map G)) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have hn (n : ℕ) :
      (∫ x, f x ∂(P.map (F n) : Measure X)) = ∫ ω, f (F n ω) ∂(P : Measure Ω) :=
    integral_map (hF n).aemeasurable f.continuous.measurable.aestronglyMeasurable
  have hg : (∫ x, f x ∂(P.map G : Measure X)) = ∫ ω, f (G ω) ∂(P : Measure Ω) :=
    integral_map hG.aemeasurable f.continuous.measurable.aestronglyMeasurable
  simp_rw [hn, hg]
  apply tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
  · intro n
    exact (f.continuous.measurable.comp (hF n)).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    exact ae_of_all _ (fun ω => f.norm_coe_le_norm (F n ω))
  · filter_upwards [hlim] with ω hω
    exact f.continuous.continuousAt.tendsto.comp hω

theorem loop_law_tendsto_of_stabilization {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) (F : ℕ → Ω → ST3.LoopCollection)
    (G : Ω → ST3.LoopCollection) (hF : ∀ n, Measurable (F n)) (hG : Measurable G)
    (hsub : ∀ᵐ ω ∂(P : Measure Ω),
      ∀ n a, (F n ω).multiplicity a ≤ (G ω).multiplicity a)
    (hstab : ∀ᵐ ω ∂(P : Measure Ω),
      ∀ a, ∀ᶠ n in atTop, (F n ω).multiplicity a = (G ω).multiplicity a) :
    Tendsto (fun n => P.map (F n)) atTop (𝓝 (P.map G)) := by
  apply law_tendsto_of_ae_tendsto P F G hF hG
  filter_upwards [hsub, hstab] with ω hωsub hωstab
  exact tendsto_of_multiplicity_stabilizes (fun n => F n ω) (G ω) hωsub hωstab

/-- An invariant input law induces an invariant output law when the measurable
readout intertwines the two actions almost everywhere. -/
theorem map_law_invariant {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (P : ProbabilityMeasure Ω) (T : Ω → Ω) (F : Ω → X) (S : X → X)
    (hT : Measurable T) (hF : Measurable F) (hS : Measurable S)
    (hP : P.map T = P)
    (hcomm : ∀ᵐ ω ∂(P : Measure Ω), S (F ω) = F (T ω)) :
    (P.map F).map S = P.map F := by
  apply Subtype.ext
  change ((P : Measure Ω).map F).map S = (P : Measure Ω).map F
  rw [Measure.map_map hS hF]
  calc
    (P : Measure Ω).map (S ∘ F) = (P : Measure Ω).map (F ∘ T) :=
      Measure.map_congr hcomm
    _ = ((P : Measure Ω).map T).map F := (Measure.map_map hF hT).symm
    _ = (P : Measure Ω).map F := by
      have hh := congrArg (fun Q : ProbabilityMeasure Ω => (Q : Measure Ω)) hP
      exact congrArg (Measure.map F) hh

/-- The same transfer when the transformed field is described in a different
coordinate space, as for inversion on a punctured plane. -/
theorem map_law_invariant_of_chart {Ω Ξ X : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace X]
    (P : ProbabilityMeasure Ω) (T R : Ω → Ξ) (F : Ω → X) (G : Ξ → X) (S : X → X)
    (hT : Measurable T) (hR : Measurable R) (hF : Measurable F)
    (hG : Measurable G) (hS : Measurable S)
    (hP : P.map T = P.map R)
    (hcomm : ∀ᵐ ω ∂(P : Measure Ω), S (F ω) = G (T ω))
    (hrecover : ∀ᵐ ω ∂(P : Measure Ω), G (R ω) = F ω) :
    (P.map F).map S = P.map F := by
  apply Subtype.ext
  change ((P : Measure Ω).map F).map S = (P : Measure Ω).map F
  rw [Measure.map_map hS hF]
  calc
    (P : Measure Ω).map (S ∘ F) = (P : Measure Ω).map (G ∘ T) :=
      Measure.map_congr hcomm
    _ = ((P : Measure Ω).map T).map G := (Measure.map_map hG hT).symm
    _ = ((P : Measure Ω).map R).map G := by
      have hh := congrArg (fun Q : ProbabilityMeasure Ξ => (Q : Measure Ξ)) hP
      exact congrArg (Measure.map G) hh
    _ = (P : Measure Ω).map (G ∘ R) := Measure.map_map hG hR
    _ = (P : Measure Ω).map F := Measure.map_congr hrecover

#print axioms law_tendsto_of_ae_tendsto
#print axioms loop_law_tendsto_of_stabilization
#print axioms map_law_invariant
#print axioms map_law_invariant_of_chart

end CriticalFK.P38
