import CriticalFK.P1298Disint

/-! The localized identity at a reference weak limit, from continuity of the localized
completion kernel in the block parameters. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BoundedContinuousFunction
namespace CriticalFK.P1298
open I01

/-- Localized completion means are asymptotically continuous functions of the parameters. -/
def RatioLimit (c : FiniteChartCode) : Prop :=
  ∀ (m : ℕ) (f : Macro →ᵇ ℝ), ∃ r : (Fin c.blocks → BlockParameter) → ℝ, Continuous r ∧
    ∀ (P : ℕ → ℝ) (a : ℕ → BlockAtoms c) (x : Fin c.blocks → BlockParameter),
      (∀ j, 1 < P j) → Tendsto P atTop atTop → (∀ j, a j ∈ supported c) →
      Tendsto (fun j => discrepancySize c (P j) (a j)) atTop (𝓝 0) →
      Tendsto (fun j => paramsOf c (P j) (a j)) atTop (𝓝 x) →
      Tendsto (fun j => kernelMean c (P j) (a j) (fun s => f s * durationCut c m s) /
        kernelMean c (P j) (a j) (durationCut c m)) atTop (𝓝 (r x))

/-- The scaled local discrepancies vanish in probability. -/
def DiscrepancyVanishes (c : FiniteChartCode) : Prop :=
  ∀ δ : ℝ, 0 < δ → Tendsto (fun P : ℝ =>
    (Measure.pi fun b => referenceBlockLaw c b P) {a | δ ≤ discrepancySize c P a}) atTop (𝓝 0)

/-- Reference atoms lie in the exact local fibres. -/
def BlocksSupported (c : FiniteChartCode) : Prop :=
  ∀ P : ℝ, 1 < P → (Measure.pi fun b => referenceBlockLaw c b P) (supported c)ᶜ = 0

theorem tape_fst (c : FiniteChartCode) (P : ℝ) (S : Set (BlockAtoms c)) :
    blockTapeLaw c P {t | t.1 ∈ S} = (Measure.pi fun b => referenceBlockLaw c b P) S := by
  have := fun b => blockLaw_probability c b P
  have := P562.blockSeedsLaw_probability
  have h : {t : BlockAtoms c × (Fin c.blocks → BlockSeeds) | t.1 ∈ S} = S ×ˢ univ := by
    ext t; simp
  rw [h, blockTapeLaw, Measure.prod_prod, measure_univ, mul_one]

theorem weak_map {X Y : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] {μ : ℕ → Measure X} {ν : Measure X}
    (h : S03.WeakLimit μ ν) (φ : X → Y) (hφ : Continuous φ) (hm : Measurable φ) :
    S03.WeakLimit (fun j => (μ j).map φ) (ν.map φ) := by
  have := h.1
  have := h.2.1
  refine ⟨fun _ => inferInstance, inferInstance, fun f => ?_⟩
  simp_rw [integral_map hm.aemeasurable f.continuous.measurable.aestronglyMeasurable]
  exact h.2.2 (f.compContinuous ⟨φ, hφ⟩)

theorem record_params (hB : I01.BlockReadoutBorel) (c : FiniteChartCode) (P : ℝ)
    (r : (b : Fin c.blocks) → LocalReading c b) (hr : ∀ b, Measurable (r b)) :
    (completedRecordLaw c P r).map recordParams =
      (blockTapeLaw c P).map (fun t => paramsOf c P t.1) := by
  have hp : Measurable (fun t : BlockAtoms c × (Fin c.blocks → BlockSeeds) =>
      paramsOf c P t.1) := (blocksOf_measurable hB c P r hr).fst
  have hq := (recordParams_continuous c).measurable
  have := completedRecord_probability' hB c P r hr
  have := (Measure.isProbabilityMeasure_map_iff (μ := completedRecordLaw c P r)
    hq.aemeasurable).2 inferInstance
  have := (Measure.isProbabilityMeasure_map_iff (μ := blockTapeLaw c P)
    hp.aemeasurable).2 inferInstance
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  have hf := f.continuous.measurable
  rw [integral_map hq.aemeasurable hf.aestronglyMeasurable,
    integral_map hp.aemeasurable hf.aestronglyMeasurable]
  have h := record_integral hB c P r hr (fun _ => 1) measurable_const 1 (by simp)
    (fun z => f z.1) (hf.comp measurable_fst) ‖f‖ (fun z => f.norm_coe_le_norm _)
  have hk : ∀ a, kernelMean c P a (fun _ => 1) = 1 := fun a => by
    have := P562.nuisanceLaw_probability c P a
    simp [kernelMean]
  simpa [hk, blocksOf] using h

end CriticalFK.P1298
