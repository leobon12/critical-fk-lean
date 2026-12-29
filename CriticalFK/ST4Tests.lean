import CriticalFK.ST4GHP
import CriticalFK.ST1WitnessLaw
import CriticalFK.ST1WitnessGeometry
import CriticalFK.ST1MarkWitness
import Mathlib.Analysis.SpecificLimits.Basic

/-! Kernel-checked finite truth tests. Conditional geometric checks identify
the exact statements which they need. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.ST4.Tests

abbrev bridge : ST1.PlanarMap 1 := ⟨ST1.oneBridge, ST1.oneBridge_planar⟩
abbrev loop : ST1.PlanarMap 1 := ⟨ST1.oneLoop, ST1.oneLoop_planar⟩

def oneSample : Sample 1 :=
  ⟨⟦ST1.bridgeEmpty⟧, ST1.cornerMarks (ST1.representative ⟦ST1.bridgeEmpty⟧).1.val⟩

theorem sample_nonempty : Nonempty (Sample 1) := ⟨oneSample⟩

def oneBridgeEmpty (a : ℝ≥0) : ST3.JointWithMesh :=
  labeledValue bridge ∅ ST1.oneBridgeMarks a
def oneBridgeFull (a : ℝ≥0) : ST3.JointWithMesh :=
  labeledValue bridge Finset.univ ST1.oneBridgeMarks a
def oneLoopEmpty (a : ℝ≥0) : ST3.JointWithMesh :=
  labeledValue loop ∅ ST1.oneLoopMarks a
def oneLoopFull (a : ℝ≥0) : ST3.JointWithMesh :=
  labeledValue loop Finset.univ ST1.oneLoopMarks a

theorem one_finite_element_type (a : ℝ≥0) :
    ∃ v : ST3.JointWithMesh, v = finiteValue a oneSample := ⟨_, rfl⟩

theorem one_area_mass (a : ℝ≥0) :
    (ST3.jointArea (oneBridgeEmpty a).1 : Measure ST3.Sphere) univ = 1 ∧
    (ST3.jointArea (oneLoopFull a).1 : Measure ST3.Sphere) univ = 1 :=
  ⟨measure_univ, measure_univ⟩

theorem one_area_unaffected_by_occupation (a : ℝ≥0) :
    ST3.jointArea (oneBridgeEmpty a).1 = ST3.jointArea (oneBridgeFull a).1 ∧
    ST3.jointArea (oneLoopEmpty a).1 = ST3.jointArea (oneLoopFull a).1 := ⟨rfl, rfl⟩

theorem one_triangle_weight : (4 * ((1 : ℕ+) : ℝ≥0∞))⁻¹ = 1 / 4 := by norm_num

theorem one_area_is_pushforward (h : FiniteMeasureFacts) (a : ℝ≥0) :
    (ST3.jointArea (oneBridgeEmpty a).1 : Measure ST3.Sphere) =
      (ST1.area ST1.oneBridge).map (uniformization bridge ST1.oneBridgeMarks) :=
  embeddedArea_exact_of h _ _

theorem one_flag_area (h : FiniteMeasureFacts) (t : ST1.Flag 1) :
    ST1.area ST1.oneBridge (Set.range (ST1.flagInclusion ST1.oneBridge t)) = 1 / 4 := by
  simpa using (h.1 1 bridge).2.1 t

theorem one_flags : Fintype.card (ST1.Flag 1) = 4 := by decide

theorem one_raw_loop_counts :
    ST1.interfaceCount ST1.oneBridge ∅ = 2 ∧
    ST1.interfaceCount ST1.oneBridge Finset.univ = 1 ∧
    ST1.interfaceCount ST1.oneLoop ∅ = 1 ∧
    ST1.interfaceCount ST1.oneLoop Finset.univ = 2 := ST1.one_interface_counts

theorem one_embedded_loop_counts (h : InterfaceLoopsExist) :
    (finiteLoops bridge ∅ ST1.oneBridgeMarks).card = 2 ∧
    (finiteLoops bridge Finset.univ ST1.oneBridgeMarks).card = 1 ∧
    (finiteLoops loop ∅ ST1.oneLoopMarks).card = 1 ∧
    (finiteLoops loop Finset.univ ST1.oneLoopMarks).card = 2 := by
  simp only [finiteLoops_card_of h]
  exact one_raw_loop_counts

theorem duplicate_count (l : ST3.NonconstantLoop) :
    (ST3.finiteCollection {l, l}).multiplicity l = 2 := by
  simp [ST3.finiteCollection]

def left : ST1.Vertex ST1.oneBridge :=
  (ST1.vertexGraph ST1.oneBridge).connectedComponentMk (0, false)
def right : ST1.Vertex ST1.oneBridge :=
  (ST1.vertexGraph ST1.oneBridge).connectedComponentMk (0, true)
def loopVertex : ST1.Vertex ST1.oneLoop :=
  (ST1.vertexGraph ST1.oneLoop).connectedComponentMk (0, false)

theorem bridge_height (a : ℝ≥0) :
    (embeddedPair bridge ST1.oneBridgeMarks a (left, right)).height = a := by
  change a * (ST1.graphDistance ST1.oneBridge left right : ℝ≥0) = a
  rw [show ST1.graphDistance ST1.oneBridge left right = 1 from ST1.oneBridge_distance]
  simp

theorem bridge_pair_in_full_graph (a : ℝ≥0) :
    embeddedPair bridge ST1.oneBridgeMarks a (left, right) ∈
      (distanceGraph bridge ST1.oneBridgeMarks a : Set ST3.GraphPoint) :=
  ⟨(left, right), rfl⟩

theorem diagonal_height {n : ℕ+} (M : ST1.PlanarMap n) (x : ST1.MarkTriple M.val)
    (a : ℝ≥0) (v : ST1.Vertex M.val) :
    (embeddedPair M x a (v, v)).height = 0 := by
  simp [embeddedPair, ST1.graphDistance]

theorem loop_height (a : ℝ≥0) :
    (embeddedPair loop ST1.oneLoopMarks a (loopVertex, loopVertex)).height = 0 :=
  diagonal_height _ _ _ _

theorem one_degree_counts :
    degree bridge left = 1 ∧ degree bridge right = 1 ∧ degree loop loopVertex = 2 := by
  decide

theorem one_FK_normalizer : ST1.FiniteModel.partitionFunction 1 = 12 :=
  ST1.partitionFunction_one

theorem one_FK_mass : ST1.FiniteModel.finiteModelMeasure 1 univ = 1 :=
  ST1.finiteModelMeasure_one_univ

theorem one_FK_atom (c : ST1.F 1) :
    ST1.FiniteModel.finiteModelMeasure 1 {c} = (ST1.oneClassWeight c : ℝ≥0∞) / 12 :=
  ST1.finiteModelMeasure_one_atom c

theorem target_is_probability (M : ST2.HMinusOne → ST2.SphereDistance) :
    IsProbabilityMeasure (targetLaw M : Measure ST3.JointWithMesh) := inferInstance

theorem ghp_target_is_probability (M : ST2.HMinusOne → ST2.SphereDistance) :
    IsProbabilityMeasure ((targetGHPRandom M).law : Measure GHPJoint) := inferInstance

theorem nonempty_ghp : Nonempty GHP := ⟨F13.toGHPspace F13.probabilityPoint⟩

theorem subcritical_parameter : ST2.Subcritical (3 / 2) := by
  constructor
  · exact (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  · norm_num

/-- An actual positive vanishing sequence witnesses consistency of the scale
requirements. This does not claim that 1/n is the FK distance normalization. -/
def exampleScales : Scales := fun n => ((n : ℕ) : ℝ≥0)⁻¹

theorem exampleScales_valid : PositiveVanishing exampleScales := by
  constructor
  · intro n
    exact inv_pos.mpr (by exact_mod_cast n.property)
  · simpa [exampleScales, size, one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))

theorem scales_nonempty : ∃ a : Scales, PositiveVanishing a :=
  ⟨exampleScales, exampleScales_valid⟩

end CriticalFK.ST4.Tests
