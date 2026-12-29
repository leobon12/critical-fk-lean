import CriticalFK.P495RoundReadouts

/-! P495: Borel area comparisons for a fixed pair of round placements. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace CriticalFK.P495
open S48 S09 S08 ST3

theorem kernel_map_family_measurable {A X Y : Type*}
    [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace Y]
    (κ : Kernel A X) [IsSFiniteKernel κ] {f : A → X → Y}
    (hf : Measurable (fun q : A × X => f q.1 q.2)) :
    Measurable (fun a => (κ a).map (f a)) := by
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  change Measurable (fun a => (κ a).map (f a) B)
  have hm (a : A) : Measurable (f a) := hf.comp measurable_prodMk_left
  simp_rw [Measure.map_apply (hm _) hB]
  exact Kernel.measurable_kernel_prodMk_left (hf hB)

def roundAreaDistance {x : FiniteMarked}
    (p₀ : RoundPlacement x false) (p₁ : RoundPlacement x true) (r : CutRecord) : ℝ≥0∞ :=
  levyProkhorovEDist
    ((ST1.area (ST1.representative x.1.2.1).1.val).map (roundColored p₀ p₁ r.2.2.1))
    ((r.1.1.2 : Measure Sphere).map (coloredTarget (readableClosedSide r)))

theorem roundAreaDistance_measurable {x : FiniteMarked}
    (p₀ : RoundPlacement x false) (p₁ : RoundPlacement x true) :
    Measurable (roundAreaDistance p₀ p₁) := by
  let κ₀ : Kernel CutRecord (Source x.1) := Kernel.const _ (ST1.area (ST1.representative x.1.2.1).1.val)
  let κ₁ : Kernel CutRecord Sphere := ⟨fun r => r.1.1.2,
    P49.state_area_measurable.comp measurable_fst.fst⟩
  have : IsMarkovKernel κ₁ := ⟨fun r => inferInstanceAs (IsProbabilityMeasure (r.1.1.2 : Measure Sphere))⟩
  have h₀ := kernel_map_family_measurable κ₀ (f := fun r => roundColored p₀ p₁ r.2.2.1) ((roundColored_measurable p₀ p₁).comp
    (measurable_fst.snd.snd.fst.prodMk measurable_snd))
  have h₁ := kernel_map_family_measurable κ₁ (f := fun r => coloredTarget (readableClosedSide r)) recordColoredTarget_measurable
  exact GMCTilings.Limit.measurable_levyProkhorovEDist h₀ h₁
    (fun _ => Measure.isFiniteMeasure_map _ _) (fun _ => Measure.isFiniteMeasure_map _ _)

def roundTest {x : FiniteMarked} (p₀ : RoundPlacement x false) (p₁ : RoundPlacement x true)
    (ε : ℝ) (r : CutRecord) : Prop :=
  roundFlagsBound p₀ ε (r.2.2.1 false) ∧ roundFlagsBound p₁ ε (r.2.2.1 true) ∧
    roundSeamBound p₀ p₁ ε r.2.2.1 ∧ roundAreaDistance p₀ p₁ r < ENNReal.ofReal ε

theorem roundTest_measurable {x : FiniteMarked}
    (p₀ : RoundPlacement x false) (p₁ : RoundPlacement x true) (ε : ℝ) :
    MeasurableSet {r | roundTest p₀ p₁ ε r} := by
  exact ((roundFlagsBound_closed p₀ ε).measurableSet.preimage
    ((measurable_pi_apply false).comp measurable_snd.snd.fst)).inter
    (((roundFlagsBound_closed p₁ ε).measurableSet.preimage
      ((measurable_pi_apply true).comp measurable_snd.snd.fst)).inter
      (((roundSeamBound_closed p₀ p₁ ε).measurableSet.preimage measurable_snd.snd.fst).inter
        (measurableSet_lt (roundAreaDistance_measurable p₀ p₁) measurable_const)))

#print axioms roundTest_measurable
end CriticalFK.P495
