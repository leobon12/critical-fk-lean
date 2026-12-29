import CriticalFK.P551Topology
import CriticalFK.I01StandardPaths
import CriticalFK.I01DefsChartCuts

/-! The space of block joints is a separable metrizable standard Borel space. -/
noncomputable section
open MeasureTheory Topology
namespace CriticalFK.P968
open I01
attribute [local instance] P186.borelSum

local instance : SecondCountableTopology (ℕ → Unit ⊕ ℝ) := inferInstance
local instance : SecondCountableTopology (ℕ → Unit ⊕ ℕ) := inferInstance
local instance : BorelSpace (ℕ → Unit ⊕ ℝ) := inferInstance
local instance : BorelSpace (ℕ → Unit ⊕ ℕ) := inferInstance

local instance : T2Space S12.PrimaryNode := by
  unfold primaryNodeTopology
  infer_instance
local instance : SecondCountableTopology S12.PrimaryNode := by
  unfold primaryNodeTopology
  infer_instance
local instance : BorelSpace S12.PrimaryNode := by
  unfold primaryNodeTopology primaryNodeMeasurable
  infer_instance
local instance : TopologicalSpace.PseudoMetrizableSpace S12.PrimaryNode := by
  unfold primaryNodeTopology
  infer_instance
local instance : TopologicalSpace.PseudoMetrizableSpace (Unit ⊕ S12.PrimaryNode) := by
  let _ : UniformSpace S12.PrimaryNode :=
    TopologicalSpace.pseudoMetrizableSpaceUniformity S12.PrimaryNode
  let _ := TopologicalSpace.pseudoMetrizableSpaceUniformity_countably_generated S12.PrimaryNode
  infer_instance

local instance : T2Space S12.PrimaryInput := by
  unfold primaryInputTopology
  infer_instance
local instance : SecondCountableTopology S12.PrimaryInput := by
  unfold primaryInputTopology
  infer_instance
local instance : BorelSpace S12.PrimaryInput := by
  unfold primaryInputTopology primaryInputMeasurable
  infer_instance
local instance : TopologicalSpace.PseudoMetrizableSpace S12.PrimaryInput := by
  unfold primaryInputTopology
  infer_instance

local instance : T2Space BlockReadout := by
  unfold blockReadoutTopology
  infer_instance
local instance : SecondCountableTopology BlockReadout := by
  unfold blockReadoutTopology
  infer_instance
local instance : BorelSpace BlockReadout := by
  unfold blockReadoutTopology blockReadoutMeasurable
  infer_instance
local instance : TopologicalSpace.PseudoMetrizableSpace BlockReadout := by
  unfold blockReadoutTopology
  infer_instance

local instance : T2Space BlockPayload := by
  unfold blockPayloadTopology
  infer_instance
local instance : SecondCountableTopology BlockPayload := by
  unfold blockPayloadTopology
  infer_instance
local instance : BorelSpace BlockPayload := by
  unfold blockPayloadTopology blockPayloadMeasurable
  infer_instance
local instance : TopologicalSpace.PseudoMetrizableSpace BlockPayload := by
  unfold blockPayloadTopology
  infer_instance


local instance : StandardBorelSpace BlockPayload := by
  unfold blockPayloadMeasurable blockReadoutMeasurable
  infer_instance
local instance : StandardBorelSpace (BlockParameter × BlockPayload) := inferInstance

local instance : T2Space EntryMode := by unfold entryModeTopology; infer_instance
local instance : SecondCountableTopology EntryMode := by unfold entryModeTopology; infer_instance
local instance : BorelSpace EntryMode := by
  unfold entryModeTopology entryModeMeasurable; infer_instance
local instance : TopologicalSpace.PseudoMetrizableSpace EntryMode := by
  unfold entryModeTopology; infer_instance
local instance : StandardBorelSpace EntryMode := by unfold entryModeMeasurable; infer_instance

local instance : T2Space ChartScales := by unfold chartScalesTopology; infer_instance
local instance : SecondCountableTopology ChartScales := by
  unfold chartScalesTopology; infer_instance
local instance : BorelSpace ChartScales := by
  unfold chartScalesTopology chartScalesMeasurable; infer_instance
local instance : TopologicalSpace.PseudoMetrizableSpace ChartScales := by
  unfold chartScalesTopology; infer_instance
local instance : StandardBorelSpace ChartScales := by unfold chartScalesMeasurable; infer_instance

variable (c : FiniteChartCode)

local instance : T2Space (ChartCut c) := by unfold chartCutTopology; infer_instance
local instance : SecondCountableTopology (ChartCut c) := by
  unfold chartCutTopology; infer_instance
local instance : BorelSpace (ChartCut c) := by
  unfold chartCutTopology chartCutMeasurable; infer_instance
local instance : TopologicalSpace.PseudoMetrizableSpace (ChartCut c) := by
  unfold chartCutTopology; infer_instance
local instance : StandardBorelSpace (ChartCut c) := by unfold chartCutMeasurable; infer_instance

instance jointT2 : T2Space (BlockJoint c) := by unfold blockJointTopology; infer_instance
instance jointSecondCountable : SecondCountableTopology (BlockJoint c) := by
  unfold blockJointTopology; infer_instance
instance jointBorel : BorelSpace (BlockJoint c) := by
  unfold blockJointTopology blockJointMeasurable; infer_instance
instance jointOpens : OpensMeasurableSpace (BlockJoint c) := (jointBorel c).opensMeasurable
instance jointMetrizable : TopologicalSpace.PseudoMetrizableSpace (BlockJoint c) := by
  unfold blockJointTopology; infer_instance
instance jointStandard : StandardBorelSpace (BlockJoint c) := by
  unfold blockJointMeasurable; infer_instance
instance jointNonempty : Nonempty (BlockJoint c) :=
  ⟨(S12.emptyPrimary, fun _ => ((fun _ => 0, fun _ => stepWordPath 0 []),
    (fun _ => (stepWordPath 0 [], 0, fun _ => 0, 0), fun _ => S12.emptyPrimary)),
    (fun _ => 0, fun _ => 0, fun _ => stepWordPath 0 []), fun _ _ => freshMode,
      fun _ _ => S12.emptyPrimary)⟩
instance treeT2 : T2Space S12.PrimaryInput := inferInstance
instance treeSecondCountable : SecondCountableTopology S12.PrimaryInput := inferInstance
instance treeMetrizable : TopologicalSpace.PseudoMetrizableSpace S12.PrimaryInput :=
  inferInstance
instance treeBorel : BorelSpace S12.PrimaryInput := inferInstance

theorem joint_fst_continuous : Continuous (fun x : BlockJoint c => x.1) := by
  unfold blockJointTopology; exact continuous_fst

end CriticalFK.P968
