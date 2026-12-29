import CriticalFK.P48RegularConvergence
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P48
open ST2 S01 P10

theorem sphereRegular_continuousMap :
    Continuous (fun g : C(Sphere, ℝ) => sphereRegular g) := by
  apply continuous_iff_seqContinuous.mpr
  intro g h hgh
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto g hgh).exists_norm_le
  let A := max C ‖h‖
  have hA : 0 ≤ A := (norm_nonneg h).trans (le_max_right _ _)
  apply sphereRegular_tendsto (fun n => (g n).continuous) h.continuous
    (fun x => (show Continuous (fun k : C(Sphere, ℝ) => k x) by fun_prop).tendsto h |>.comp hgh) A hA
  · intro n x
    exact ((g n).norm_coe_le_norm x).trans ((hC (g n) (mem_range_self n)).trans (le_max_left _ _))
  · intro x
    exact (h.norm_coe_le_norm x).trans (le_max_right _ _)

theorem sphereRegular_measurable_family {A : Type*} [MeasurableSpace A]
    (g : A → Sphere → ℝ) (hg : ∀ a, Continuous (g a))
    (hm : ∀ x, Measurable (fun a => g a x)) :
    Measurable (fun a => sphereRegular (g a)) := by
  letI : SecondCountableTopology Sphere := P10.sphere_secondCountable
  let G : A → C(Sphere, ℝ) := fun a => ⟨g a, hg a⟩
  have hG : Measurable G := ContinuousMap.measurable_iff_eval.mpr hm
  exact sphereRegular_continuousMap.measurable.comp hG

theorem sphereRegular_continuous_family {A : Type*} [TopologicalSpace A]
    (g : A → Sphere → ℝ) (hg : Continuous (fun p : A × Sphere => g p.1 p.2)) :
    Continuous (fun a => sphereRegular (g a)) :=
  sphereRegular_continuousMap.comp (ContinuousMap.curry ⟨_, hg⟩).continuous

end CriticalFK.P48
