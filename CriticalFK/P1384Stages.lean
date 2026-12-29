import CriticalFK.P542Law
import CriticalFK.P538ELMeasurable

/-! P1384: a lower bound for the limit of one test passes back along a recoupling with the same laws of the stages. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P1384
open CriticalFK.S15 CriticalFK.I01 CriticalFK.P542

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- The inverse comparison charts of each stage have the same law for x (at r j) and for y (at j). Nothing is asked of the
joint law with the finite map or with the limit sphere, nor between two stages. -/
def SameCharts (x : RawSurfaceData Ω) (y : RawSurfaceData Ω') (r : ℕ → ℕ) : Prop :=
  let _ : MeasurableSpace SphereContinuous := borel _
  ∀ j, Measurable (fun ω => (rawStage x (r j) ω).2.1.2) ∧ Measurable (fun ω => (rawStage y j ω).2.1.2) ∧
    y.primary.law.map (fun ω => (rawStage y j ω).2.1.2) = x.primary.law.map fun ω => (rawStage x (r j) ω).2.1.2

/-- The old clause implies the new one. -/
theorem sameCharts_of {x : RawSurfaceData Ω} {y : RawSurfaceData Ω'} {r : ℕ → ℕ} (h : SameRawStages x y r) :
    SameCharts x y r := by
  let _ : MeasurableSpace SphereContinuous := borel _
  intro j
  have hc : Measurable fun s : RawStage => s.2.1.2 := measurable_snd.fst.snd
  obtain ⟨h1, h2, h3⟩ := h.2 j
  refine ⟨hc.comp h1, hc.comp h2, ?_⟩
  have := congrArg (Measure.map fun s : RawStage => s.2.1.2) h3
  rwa [Measure.map_map hc h2, Measure.map_map hc h1] at this

/-- The stages whose test (q,k) is longer than b. -/
def long (q k : ℕ) (b : ℝ≥0∞) : Set SphereContinuous := {f | b < P538.bufferedELReader q k f}

theorem measurableSet_long (q k : ℕ) (b : ℝ≥0∞) : @MeasurableSet _ (borel SphereContinuous) (long q k b) := by
  let _ : MeasurableSpace SphereContinuous := borel _
  exact (P538.bufferedELReader_measurable q k) measurableSet_Ioi

theorem long_iff (x : RawSurfaceData Ω) (j q k : ℕ) (b : ℝ≥0∞) (ω : Ω) :
    (rawStage x j ω).2.1.2 ∈ long q k b ↔ b < extremalLength roundArea (testFam (primaryCoordinate x.primary ω j) q k) :=
  Iff.rfl

theorem long_back {x : RawSurfaceData Ω} {y : RawSurfaceData Ω'} [IsProbabilityMeasure x.primary.law]
    [IsProbabilityMeasure y.primary.law] {r : ℕ → ℕ} (hr : StrictMono r) (hxy : SameCharts x y r)
    (hl : HasRawELLimits x (fun _ => 1)) (q k : ℕ) (a : ℝ≥0∞)
    (h : ∀ᵐ ω ∂y.primary.law, a ≤ liminf (fun j => extremalLength roundArea
      (testFam (primaryCoordinate y.primary ω j) q k)) atTop) :
    ∀ᵐ ω ∂x.primary.law, a ≤ liminf (fun j => extremalLength roundArea
      (testFam (primaryCoordinate x.primary ω j) q k)) atTop := by
  have key : ∀ b < a, ∀ᵐ ω ∂x.primary.law, b ≤ liminf (fun j => extremalLength roundArea
      (testFam (primaryCoordinate x.primary ω j) q k)) atTop := by
    intro b hb
    let _ : MeasurableSpace SphereContinuous := borel _
    have hS := measurableSet_long q k b
    have hSx : ∀ j, MeasurableSet ((fun ω => (rawStage x (r j) ω).2.1.2) ⁻¹' long q k b) := fun j => (hxy j).1 hS
    have hSy : ∀ j, MeasurableSet ((fun ω => (rawStage y j ω).2.1.2) ⁻¹' long q k b) := fun j => (hxy j).2.1 hS
    have hlaw : ∀ j, x.primary.law ((fun ω => (rawStage x (r j) ω).2.1.2) ⁻¹' long q k b) =
        y.primary.law ((fun ω => (rawStage y j ω).2.1.2) ⁻¹' long q k b) := fun j => by
      rw [← Measure.map_apply (hxy j).1 hS, ← Measure.map_apply (hxy j).2.1 hS, (hxy j).2.2]
    have hy1 : ∀ᵐ ω ∂y.primary.law, ∀ᶠ j in atTop, ω ∈ (fun ω => (rawStage y j ω).2.1.2) ⁻¹' long q k b := by
      filter_upwards [h] with ω hω
      exact eventually_lt_of_lt_liminf (hb.trans_le hω)
    have hy2 : Tendsto (fun j => y.primary.law ((fun ω => (rawStage y j ω).2.1.2) ⁻¹' long q k b)) atTop (𝓝 1) := by
      have := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := y.primary.law) atTop
        (A := univ) MeasurableSet.univ hSy (hy1.mono fun ω hω => hω.mono fun j hj => by simpa using hj)
      rwa [measure_univ] at this
    let A : ℕ → Set Ω := fun j => (fun ω => (rawStage x (r j) ω).2.1.2) ⁻¹' long q k b
    have h1 : 1 ≤ x.primary.law (limsup A atTop) := by
      refine le_of_forall_lt fun e he => ?_
      obtain ⟨e', h2, h3⟩ := exists_between he
      obtain ⟨N, hN⟩ := eventually_atTop.1 (hy2.eventually_const_le h3)
      refine h2.trans_le ?_
      rw [← limsup_nat_add A N]
      exact IGBlueprint.Lib.N27_1.le_measure_limsup (fun n => hSx (n + N)) fun n => by
        rw [show x.primary.law (A (n + N)) = _ from hlaw (n + N)]; exact hN _ (Nat.le_add_left _ _)
    have h2 : MeasurableSet (limsup A atTop) := MeasurableSet.measurableSet_limsup hSx
    filter_upwards [(mem_ae_iff_prob_eq_one h2).2 (le_antisymm prob_le_one h1), raw_limits hl] with ω hω hlim
    exact ge_of_tendsto_of_frequently ((hlim q k).comp hr.tendsto_atTop)
      ((mem_limsup_iff_frequently_mem.1 hω).mono fun j hj => le_of_lt hj)
  have hall : ∀ᵐ ω ∂x.primary.law, ∀ b : ℚ, ((b : ℝ).toNNReal : ℝ≥0∞) < a →
      ((b : ℝ).toNNReal : ℝ≥0∞) ≤ liminf (fun j => extremalLength roundArea
        (testFam (primaryCoordinate x.primary ω j) q k)) atTop := by
    refine ae_all_iff.2 fun b => ?_
    by_cases hb : ((b : ℝ).toNNReal : ℝ≥0∞) < a
    · exact (key _ hb).mono fun ω h _ => h
    · exact ae_of_all _ fun ω h => absurd h hb
  filter_upwards [hall] with ω hω
  refine le_of_forall_lt fun e he => ?_
  obtain ⟨b, -, h1, h2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 he
  exact h1.trans_le (hω b h2)

end CriticalFK.P1384
