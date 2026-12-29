import CriticalFK.P551Basic
import CriticalFK.P186Arrays

noncomputable section
open MeasureTheory Topology
namespace CriticalFK.P551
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
  letI : UniformSpace S12.PrimaryNode :=
    TopologicalSpace.pseudoMetrizableSpaceUniformity S12.PrimaryNode
  letI := TopologicalSpace.pseudoMetrizableSpaceUniformity_countably_generated S12.PrimaryNode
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

instance referenceSpaceT2 : T2Space (BlockParameter × BlockPayload) := inferInstance
instance referenceSpaceSecondCountable : SecondCountableTopology (BlockParameter × BlockPayload) :=
  inferInstance
instance referenceSpaceBorel : BorelSpace (BlockParameter × BlockPayload) := inferInstance
instance referenceSpaceMetrizable :
    TopologicalSpace.PseudoMetrizableSpace (BlockParameter × BlockPayload) := inferInstance

end CriticalFK.P551
