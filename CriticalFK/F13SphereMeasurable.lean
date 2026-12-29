import CriticalFK.F13SphereRepresentation
import CriticalFK.F13ReadoutMeasurable
import CriticalFK.F13ST4Foundation

/-! The ST4 sphere readout is Borel, including its default values off metric codes. -/
noncomputable section
open Set Filter Topology MeasureTheory
namespace CriticalFK.F13

section Canonical
local instance sphereReadoutInstance1 : TopologicalSpace GHPspace.{0} := ghpMetric.toUniformSpace.toTopologicalSpace
local instance sphereReadoutInstance2 : MeasurableSpace GHPspace.{0} := ghpMeasurable
local instance sphereReadoutInstance3 : BorelSpace GHPspace.{0} := ghpBorel

theorem sphereClass_measurable_core :
    Measurable (fun p : ST3.AreaMeasure × ST2.SphereDistance =>
      toGHPspace (ST4.sphereMM p.1 p.2)) := by
  let S : Set (ST3.AreaMeasure × ST2.SphereDistance) := {p | SphereMetricCode p.2}
  have hS : MeasurableSet S := measurableSet_sphereMetricCode.preimage measurable_snd
  apply measurable_of_restrict_of_restrict_compl hS
  · apply toGHPspace_measurable_of_embedded_core
      (fun p : S => p.val.1) (fun p => ST4.fullGraph p.val.2)
      (fun p => ST4.sphereMM p.val.1 p.val.2)
    · exact measurable_fst.comp measurable_subtype_coe
    · exact P60.FullGraphMeasurable_of.comp (measurable_snd.comp measurable_subtype_coe)
    · intro p
      exact representsSphere_embedded (sphereMM_represents _ _ p.property)
  · have he : Sᶜ.domRestrict (fun p => toGHPspace (ST4.sphereMM p.1 p.2)) =
        fun _ => toGHPspace probabilityPoint := by
      funext p
      have hn : ¬ ∃ X, ST4.RepresentsSphere p.val.1 p.val.2 X :=
        fun h => p.property ((representsSphere_exists_iff _ _).1 h)
      simp only [Set.domRestrict, ST4.sphereMM, dif_neg hn]
    rw [he]
    exact measurable_const

theorem sphereClass_measurable :
    @Measurable (ST3.AreaMeasure × ST2.SphereDistance) ST4.GHP inferInstance
      ST4.ghpMeasurable (fun p => toGHPspace (ST4.sphereMM p.1 p.2)) := by
  change @Measurable _ _ _ (@borel GHPspace ST4.ghpTopology) _
  rw [st4_ghp_topology_eq]
  exact sphereClass_measurable_core

end Canonical

local instance st4ReadoutTopology : TopologicalSpace ST4.GHP := ST4.ghpTopology
local instance st4ReadoutMeasurable : MeasurableSpace ST4.GHP := ST4.ghpMeasurable
local instance st4ReadoutBorel : BorelSpace ST4.GHP := ST4.ghpBorel
local instance sphereReadoutInstance4 : SecondCountableTopology ST4.GHP := by
  change @SecondCountableTopology _ ST4.ghpTopology
  rw [st4_ghp_topology_eq]
  infer_instance
local instance sphereReadoutInstance5 : SecondCountableTopology ST3.LoopCollection := ST3.collection_secondCountable

theorem targetGHPValue_measurable {M : ST2.HMinusOne → ST2.SphereDistance}
    (hM : Measurable M) : Measurable (ST4.targetGHPValue M) := by
  have hf : Measurable (fun s : ST2.State => s.1) := continuous_fst.measurable
  have ha : Measurable (fun s : ST2.State => s.2) := continuous_snd.measurable
  have hdata : Measurable (fun s : ST4.DecoratedSample => (s.1.2, M s.1.1)) :=
    (ha.comp measurable_fst).prodMk (hM.comp (hf.comp measurable_fst))
  change @Measurable _ (ST4.GHP × ST3.AreaMeasure × ST3.LoopCollection) _
    (borel _) _
  have he : (inferInstance : MeasurableSpace (ST4.GHP × ST3.AreaMeasure × ST3.LoopCollection)) =
      borel (ST4.GHP × ST3.AreaMeasure × ST3.LoopCollection) := BorelSpace.measurable_eq
  rw [← he]
  exact (sphereClass_measurable.comp hdata).prodMk
    ((ha.comp measurable_fst).prodMk measurable_snd)

end CriticalFK.F13
