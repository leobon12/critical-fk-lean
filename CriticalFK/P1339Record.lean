import CriticalFK.P1339Readable
import CriticalFK.P186Arrays
import CriticalFK.I01DefsChartCuts

/-! P1339: the joint record has its product/J1 Borel structure, is separable
metrizable, and its finite laws are readable. -/
noncomputable section
open MeasureTheory Topology
namespace CriticalFK.P1339
open I01
attribute [local instance] P186.borelSum

/-- The four topological facts which the probability argument uses. -/
structure Good (X : Type) [TopologicalSpace X] [MeasurableSpace X] : Prop where
  t2 : T2Space X
  second : SecondCountableTopology X
  borel : BorelSpace X
  metrizable : TopologicalSpace.PseudoMetrizableSpace X
  readable : Readable X

theorem Good.of_polish (X : Type) [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X]
    [BorelSpace X] [Nonempty X] : Good X :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, .of_standard X⟩

theorem Good.prod {X Y : Type} [TopologicalSpace X] [MeasurableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] (hX : Good X) (hY : Good Y) : Good (X × Y) := by
  obtain ⟨_, _, _, _, rX⟩ := hX
  obtain ⟨_, _, _, _, rY⟩ := hY
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, rX.prod rY⟩

theorem Good.pi {ι : Type} [Countable ι] {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    (hX : Good X) : Good (ι → X) := by
  obtain ⟨_, _, _, _, rX⟩ := hX
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, .pi fun _ => rX⟩

theorem Good.option {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    (hX : Good X) : Good (Unit ⊕ X) := by
  obtain ⟨_, _, _, _, rX⟩ := hX
  let : UniformSpace X := TopologicalSpace.pseudoMetrizableSpaceUniformity X
  let := TopologicalSpace.pseudoMetrizableSpaceUniformity_countably_generated X
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance,
    (Readable.of_standard Unit).sum rX⟩

theorem good_path : Good S12.SidePath :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, readable_path⟩

theorem good_real : Good ℝ := .of_polish ℝ
theorem good_labels : Good (ℕ → Unit ⊕ ℝ) := .pi (.option good_real)
theorem good_order : Good (ℕ → Unit ⊕ ℕ) := .pi (.option (.of_polish ℕ))
theorem good_bool : Good Bool := .of_polish Bool
theorem good_mass : Good ENNReal := .of_polish ENNReal

theorem good_node : Good S12.PrimaryNode :=
  (Good.of_polish ℕ).prod <| good_bool.prod <| good_bool.prod <| good_real.prod <|
    good_mass.prod <| good_mass.prod <| good_path.prod <| good_labels.prod good_order

theorem good_input : Good S12.PrimaryInput := .pi (.option good_node)

theorem good_readout : Good BlockReadout :=
  good_path.prod <| good_mass.prod <| (Good.pi good_real).prod good_mass

theorem good_payload : Good BlockPayload := (Good.pi good_readout).prod (.pi good_input)

theorem good_parameter : Good BlockParameter := (Good.pi good_real).prod (.pi good_path)

theorem good_mode : Good EntryMode :=
  good_bool.prod <| (good_bool.prod good_bool).prod <| good_labels.prod good_order

theorem good_scales : Good ChartScales :=
  (Good.pi good_real).prod <| (Good.pi good_real).prod (.pi good_path)

theorem good_cut (c : FiniteChartCode) : Good (ChartCut c) :=
  good_scales.prod <| (Good.pi (.pi good_mode)).prod (.pi (.pi good_input))

theorem good_joint (c : FiniteChartCode) : Good (BlockJoint c) :=
  good_input.prod <| (Good.pi (good_parameter.prod good_payload)).prod (good_cut c)

end CriticalFK.P1339
