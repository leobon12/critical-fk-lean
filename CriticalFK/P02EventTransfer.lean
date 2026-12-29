import CriticalFK.P02LocalTransfer
import AlmostSureLFPP.Fat0Core
import LQGMetric.Field.StandardBorelRange

/-! Transfer of geometric events, without a Borel description of the event.
Only the reference sample space needs to be standard Borel. -/
noncomputable section
open MeasureTheory Set Topology IGBlueprint
open scoped ENNReal
namespace CriticalFK.P02

variable {U : Window}

/-- Descent to the centered reference law also works for arbitrary predicates.
This is useful for existence of paths and simultaneous geometric properties. -/
theorem transfer_moduloConstants_property (ρ : Test U)
    (hρ : (∫ z : ℂ, ρ z) = 1)
    {Ω Ω₀ : Type} [MeasurableSpace Ω] [MeasurableSpace Ω₀]
    [StandardBorelSpace Ω₀]
    (P : Measure Ω) (P₀ : Measure Ω₀) [IsFiniteMeasure P₀]
    (h : Ω → Fld U) (g : Ω₀ → Fld U)
    (hh : Measurable h) (hg : Measurable g)
    (hac : P.map (moduloConstants U ∘ h) ≪ P₀.map (moduloConstants U ∘ g))
    (E : Fld U → Prop) (hinv : ∀ η c, E (shift η c) ↔ E η)
    (he : ∀ᵐ ω ∂P₀, E (g ω)) : ∀ᵐ ω ∂P, E (h ω) := by
  have hac' : (P.map h).map (moduloConstants U) ≪
      (P₀.map g).map (moduloConstants U) := by
    simpa only [Measure.map_map measurable_moduloConstants hh,
      Measure.map_map measurable_moduloConstants hg] using hac
  have hc := centered_law_absolutelyContinuous ρ hρ (P.map h) (P₀.map g) hac'
  rw [Measure.map_map (measurable_centered ρ) hh,
    Measure.map_map (measurable_centered ρ) hg] at hc
  have he₀ : ∀ᵐ ω ∂P₀, E (centered ρ (g ω)) := by
    filter_upwards [he] with ω hω
    exact (hinv (g ω) (-(g ω) ρ)).2 hω
  have he₁ := AlmostSureLFPP.Fat0.ae_map_of_ae P₀
    ((measurable_centered ρ).comp hg).aemeasurable he₀
  have he₂ := ae_of_ae_map ((measurable_centered ρ).comp hh).aemeasurable (hc.ae_le he₁)
  filter_upwards [he₂] with ω hω
  exact (hinv (h ω) (-(h ω) ρ)).1 hω

/-- Each deterministic local AC patch transfers every shift-invariant property,
including predicates containing uncountable geometric quantifiers. -/
theorem locallyAC_transfer_property {Ω : Type} [MeasurableSpace Ω]
    (O : Window) (P : Measure Ω) (h : Ω → Fld O) (hh : LocallyAC O P h)
    (z : ℂ) (hz : z ∈ (O : Set ℂ)) :
    ∃ r : ℝ, 0 < r ∧ Metric.closedBall z r ⊆ (O : Set ℂ) ∧
      ∃ μ : Measure LQGMetric.DistC, IsProbabilityMeasure μ ∧
        LQGMetric.IsWholePlaneGFF id μ ∧
        ∀ E : Fld (disk z r) → Prop,
          (∀ η c, E (shift η c) ↔ E η) →
          (∀ᵐ g ∂μ, E (LQGMetric.restrictTo (disk z r) g)) →
          ∀ᵐ ω ∂P, E (restrictField (disk z r) (h ω)) := by
  obtain ⟨r, hr, hsub, μ, hprob, hg, hac⟩ := hh.2 z hz
  refine ⟨r, hr, hsub, μ, hprob, hg, ?_⟩
  letI := hprob
  intro E hinv he
  have hU : disk z r ≤ O := Metric.ball_subset_closedBall.trans hsub
  obtain ⟨ρ, hρ⟩ := IGBlueprint.Lib.N25_2Pin.exists_mass_one
    (V := disk z r) ⟨z, Metric.mem_ball_self hr⟩
  exact transfer_moduloConstants_property ρ hρ P μ
    (fun ω => restrictField (disk z r) (h ω)) (LQGMetric.restrictTo (disk z r))
    ((IGBlueprint.Lib.N2_3R.measurable_restrictField hU).comp hh.1)
    (LQGMetric.measurable_restrictTo (disk z r)) hac E hinv he

end CriticalFK.P02
