import CriticalFK.P02Definitions
import LQGMetric.Prob.PolishContinuousMap
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! Borel reconstruction of continuous distance functions from a countable dense
set. The reconstruction is total and has a deterministic default off its range. -/
noncomputable section
open MeasureTheory Set Topology IGBlueprint
open scoped ENNReal
namespace CriticalFK.P02

/-- Countably many distance entries suffice for a Borel continuous code. -/
theorem exists_distance_decoder (U : Window) :
    ∃ decode : (U × U → ℝ≥0∞) → Distance U, Measurable decode ∧
      ∀ d : Distance U, decode d = d := by
  obtain ⟨s, hsc, hsd⟩ := TopologicalSpace.exists_countable_dense (U × U)
  let : Countable s := hsc.to_subtype
  let : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  let : PolishSpace (Distance U) := LQGMetric.polishSpace_continuousMap _ _
  let e : Distance U → (s → ℝ≥0∞) := fun d x => d x
  have he : Measurable e := measurable_pi_iff.mpr fun x => ContinuousMap.measurable_eval (x : U × U)
  have hinj : Function.Injective e := by
    intro d e h
    apply ContinuousMap.coe_injective
    exact Continuous.ext_on hsd d.continuous e.continuous fun x hx => congrFun h ⟨x, hx⟩
  obtain ⟨g, hg, hge⟩ := he.measurableEmbedding hinj |>.exists_measurable_extend
    measurable_id (fun _ => ⟨0⟩)
  refine ⟨fun a => g (fun x : s => a x), hg.comp ?_, ?_⟩
  · exact measurable_pi_iff.mpr fun x => measurable_pi_apply (x : U × U)
  · intro d
    exact congrFun hge d

/-- Apply the Borel decoder to any measurable raw kernel. -/
theorem exists_continuous_kernel_version {X : Type} [MeasurableSpace X]
    (U : Window) (F : X → U × U → ℝ≥0∞) (hF : Measurable F) :
    ∃ G : X → Distance U, Measurable G ∧
      ∀ x, Continuous (F x) → ∀ p, G x p = F x p := by
  obtain ⟨decode, hm, he⟩ := exists_distance_decoder U
  refine ⟨decode ∘ F, hm.comp hF, ?_⟩
  intro x hx p
  exact congrArg (fun d : Distance U => d p) (he ⟨F x, hx⟩)

end CriticalFK.P02
