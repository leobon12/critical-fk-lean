import CriticalFK.P02Normalization
import IGBlueprint.Lib.N2_3Restrict
import IGBlueprint.Lib.N25_2Pin

/-! Passing from the mean-zero cylinder law to a chosen normalized field law.
No measurable selector, regular conditional probability, or independence of the
actual field constant is assumed. -/
noncomputable section
open MeasureTheory Set Topology IGBlueprint
open scoped ENNReal
namespace CriticalFK.P02

variable {U : Window}

theorem measurable_moduloConstants : Measurable (moduloConstants U) := by
  apply Measurable.of_eval
  intro φ
  exact LQGMetric.measurable_distOn_apply φ.1

/-- Normalization is measurable from the mean-zero observations themselves. -/
theorem measurable_centered_modulo (ρ : Test U) (hρ : (∫ z : ℂ, ρ z) = 1) :
    Measurable[MeasurableSpace.comap (moduloConstants U) inferInstance] (centered ρ) := by
  let : MeasurableSpace (Fld U) := MeasurableSpace.comap (moduloConstants U) inferInstance
  apply LQGMetric.measurable_distOn_iff.mpr
  intro φ
  let ψ : Test U := φ - (∫ z : ℂ, φ z) • ρ
  have hi (τ : Test U) : Integrable (fun z : ℂ => τ z) volume :=
    τ.continuous.integrable_of_hasCompactSupport τ.hasCompactSupport
  have hψ : (∫ z : ℂ, ψ z) = 0 := by
    change (∫ z : ℂ, φ z - (∫ w : ℂ, φ w) * ρ z) = 0
    rw [integral_sub (hi φ) ((hi ρ).const_mul _), integral_const_mul, hρ]
    ring
  have he : (fun h : Fld U => centered ρ h φ) =
      fun h => moduloConstants U h ⟨ψ, hψ⟩ := by
    funext h
    rw [centered_apply]
    change h φ - h ρ * (∫ z : ℂ, φ z) = h (φ - (∫ z : ℂ, φ z) • ρ)
    rw [map_sub, map_smul]
    simp only [smul_eq_mul]
    ring
  rw [he]
  have ho : Measurable (moduloConstants U) := Measurable.of_comap_le le_rfl
  exact (measurable_pi_iff.mp ho) ⟨ψ, hψ⟩

/-- A measure-class statement for a coarser observation implies the same
statement for every measurable function of that observation. -/
theorem map_absolutelyContinuous_of_observation
    {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (a : X → Y) (b : X → Z) (ha : Measurable a) (hb : Measurable b)
    (hab : Measurable[MeasurableSpace.comap a inferInstance] b)
    (μ ν : Measure X) (hac : μ.map a ≪ ν.map a) : μ.map b ≪ ν.map b := by
  apply Measure.AbsolutelyContinuous.mk
  intro S hS hνS
  obtain ⟨T, hT, he⟩ := MeasurableSpace.measurableSet_comap.mp (hab hS)
  rw [Measure.map_apply hb hS, ← he]
  have ht : ν.map a T = 0 := by
    rw [Measure.map_apply ha hT, he, ← Measure.map_apply hb hS]
    exact hνS
  simpa only [Measure.map_apply ha hT] using hac ht

/-- D2.1's actual modulo-constant absolute continuity, without strengthening it
to absolute continuity of the field including its actual additive constant. -/
theorem centered_law_absolutelyContinuous (ρ : Test U) (hρ : (∫ z : ℂ, ρ z) = 1)
    (μ ν : Measure (Fld U)) (hac : μ.map (moduloConstants U) ≪ ν.map (moduloConstants U)) :
    μ.map (centered ρ) ≪ ν.map (centered ρ) :=
  map_absolutelyContinuous_of_observation (moduloConstants U) (centered ρ)
    measurable_moduloConstants (measurable_centered ρ) (measurable_centered_modulo ρ hρ) μ ν hac

/-- The field-valued form, ready for applying a homogeneous local metric event. -/
theorem transfer_moduloConstants_event (ρ : Test U) (hρ : (∫ z : ℂ, ρ z) = 1)
    {Ω Ω₀ : Type} [MeasurableSpace Ω] [MeasurableSpace Ω₀]
    (P : Measure Ω) (P₀ : Measure Ω₀) (h : Ω → Fld U) (g : Ω₀ → Fld U)
    (hh : Measurable h) (hg : Measurable g)
    (hac : P.map (moduloConstants U ∘ h) ≪ P₀.map (moduloConstants U ∘ g))
    (E : Set (Fld U)) (hE : MeasurableSet E)
    (hinv : ∀ η c, shift η c ∈ E ↔ η ∈ E) (he : ∀ᵐ ω ∂P₀, g ω ∈ E) :
    ∀ᵐ ω ∂P, h ω ∈ E := by
  have hac' : (P.map h).map (moduloConstants U) ≪ (P₀.map g).map (moduloConstants U) := by
    simpa only [Measure.map_map measurable_moduloConstants hh,
      Measure.map_map measurable_moduloConstants hg] using hac
  have hc := centered_law_absolutelyContinuous ρ hρ (P.map h) (P₀.map g) hac'
  rw [Measure.map_map (measurable_centered ρ) hh,
    Measure.map_map (measurable_centered ρ) hg] at hc
  exact transfer_centered_event ρ P P₀ h g hh hg hc E hE hinv he

/-- Each point has a deterministic disk on which EVERY measurable shift-invariant
reference event transfers. The disk and reference law are chosen before E. -/
theorem locallyAC_transfer {Ω : Type} [MeasurableSpace Ω]
    (O : Window) (P : Measure Ω) (h : Ω → Fld O) (hh : LocallyAC O P h)
    (z : ℂ) (hz : z ∈ (O : Set ℂ)) :
    ∃ r : ℝ, 0 < r ∧ Metric.closedBall z r ⊆ (O : Set ℂ) ∧
      ∃ μ : Measure LQGMetric.DistC, IsProbabilityMeasure μ ∧
        LQGMetric.IsWholePlaneGFF id μ ∧
        ∀ E : Set (Fld (disk z r)), MeasurableSet E →
          (∀ η c, shift η c ∈ E ↔ η ∈ E) →
          (∀ᵐ g ∂μ, LQGMetric.restrictTo (disk z r) g ∈ E) →
          ∀ᵐ ω ∂P, restrictField (disk z r) (h ω) ∈ E := by
  obtain ⟨r, hr, hsub, μ, hprob, hg, hac⟩ := hh.2 z hz
  refine ⟨r, hr, hsub, μ, hprob, hg, ?_⟩
  intro E hE hinv he
  have hU : disk z r ≤ O := Metric.ball_subset_closedBall.trans hsub
  obtain ⟨ρ, hρ⟩ := IGBlueprint.Lib.N25_2Pin.exists_mass_one
    (V := disk z r) ⟨z, Metric.mem_ball_self hr⟩
  exact transfer_moduloConstants_event ρ hρ P μ
    (fun ω => restrictField (disk z r) (h ω)) (LQGMetric.restrictTo (disk z r))
    ((IGBlueprint.Lib.N2_3R.measurable_restrictField hU).comp hh.1)
    (LQGMetric.measurable_restrictTo (disk z r)) hac E hE hinv he

end CriticalFK.P02
