import CriticalFK.F13SphereMeasurable
import CriticalFK.F13ST4Representations

/-! Borel measurability of the exact finite and continuum ST4 joint readouts. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal
namespace CriticalFK.F13

local instance st4ObservableInstance1 : TopologicalSpace ST4.GHP := ST4.ghpTopology
local instance st4ObservableInstance2 : MeasurableSpace ST4.GHP := ST4.ghpMeasurable
local instance st4ObservableInstance3 : BorelSpace ST4.GHP := ST4.ghpBorel
local instance st4ObservableInstance4 : SecondCountableTopology ST4.GHP := by
  change @SecondCountableTopology _ ST4.ghpTopology
  rw [st4_ghp_topology_eq]
  infer_instance
local instance st4ObservableInstance5 : SecondCountableTopology ST3.LoopCollection := ST3.collection_secondCountable

theorem st4Joint_measurable_iff {Ω : Type*} [MeasurableSpace Ω]
    (g : Ω → ST4.GHP) (a : Ω → ST3.AreaMeasure) (l : Ω → ST3.LoopCollection) :
    @Measurable Ω ST4.GHPJoint _ ST4.ghpJointMeasurable (fun ω => (g ω, a ω, l ω)) ↔
      Measurable g ∧ Measurable a ∧ Measurable l := by
  have hm : ST4.ghpJointMeasurable =
      inferInstanceAs (MeasurableSpace (ST4.GHP × ST3.AreaMeasure × ST3.LoopCollection)) :=
    (BorelSpace.measurable_eq (α := ST4.GHP × ST3.AreaMeasure × ST3.LoopCollection)).symm
  change @Measurable Ω ST4.GHPJoint _ ST4.ghpJointMeasurable
    (fun ω => (g ω, a ω, l ω)) ↔ _
  rw [hm]
  exact ⟨fun h => ⟨h.fst, h.snd.fst, h.snd.snd⟩,
    fun ⟨hg, ha, hl⟩ => hg.prodMk (ha.prodMk hl)⟩

theorem finiteClass_measurable (n : ℕ+) (a : ℝ≥0) :
    Measurable (fun s : ST4.Sample n =>
      toGHPspace (ST4.finiteMM (ST1.representative s.1).1 a)) := by
  intro U hU
  apply MeasurableSpace.measurableSet_iInf.mpr
  change ∀ c : ST1.F n, MeasurableSet
    ((fun _ : ST1.MarkTriple (ST1.representative c).1.val =>
      toGHPspace (ST4.finiteMM (ST1.representative c).1 a)) ⁻¹' U)
  intro c
  exact measurable_const hU

theorem finiteGHPValue_measurable (h : ST4.FiniteObservablesMeasurable)
    (n : ℕ+) (a : ℝ≥0) : Measurable (@ST4.finiteGHPValue n a) := by
  unfold ST4.finiteGHPValue
  apply (st4Joint_measurable_iff _ _ _).2
  have hp := (ST3.jointState_measurable_iff
    (fun s : ST4.Sample n => ST4.embeddedArea (ST1.representative s.1).1 s.2)
    (fun s => ST4.distanceGraph (ST1.representative s.1).1 s.2 a)
    (fun s => ST4.loopCollection (ST1.representative s.1).1 (ST1.representative s.1).2 s.2)).1
      (h n a).fst
  exact ⟨finiteClass_measurable n a, hp.1, hp.2.2⟩

theorem GHPObservablesMeasurable_of (hFinite : ST4.FiniteSetup)
    (h6 : S01.P2_6) (h9 : S01.P2_9) (hm : S02.P2_16) :
    ST4.GHPObservablesMeasurable := by
  refine ⟨fun n a _ => finiteGHPValue_measurable hFinite.2.2 n a, ?_⟩
  intro ξ D hD
  exact targetGHPValue_measurable (P60.TargetAll_of h6 h9 P02.U2_6_metric_input_of hm ξ D hD).1.measurable_metric

end CriticalFK.F13
