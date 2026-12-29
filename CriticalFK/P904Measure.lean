import CriticalFK.P622Plan

/-! Finite measures supported on the two chart images. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P904
open S49 P622

/-- Two dominated measures on disjoint sets are the full restrictions once
the sum of their masses is the mass of the ambient finite measure. -/
theorem two_restrictions {X : Type*} [MeasurableSpace X]
    (μ ν₀ ν₁ : Measure X) [IsFiniteMeasure μ] {A B : Set X}
    (hB : MeasurableSet B) (hd : Disjoint A B)
    (h₀ : ν₀ ≤ μ) (h₁ : ν₁ ≤ μ)
    (s₀ : ∀ᵐ x ∂ν₀, x ∈ A) (s₁ : ∀ᵐ x ∂ν₁, x ∈ B)
    (ht : ν₀ univ + ν₁ univ = μ univ) :
    ν₀ = μ.restrict A ∧ ν₁ = μ.restrict B := by
  have r₀ : ν₀.restrict A = ν₀ := Measure.restrict_eq_self_of_ae_mem s₀
  have r₁ : ν₁.restrict B = ν₁ := Measure.restrict_eq_self_of_ae_mem s₁
  have l₀ : ν₀ ≤ μ.restrict A := by
    rw [← r₀]
    exact Measure.restrict_mono_measure h₀ A
  have l₁ : ν₁ ≤ μ.restrict B := by
    rw [← r₁]
    exact Measure.restrict_mono_measure h₁ B
  have hl : ν₀ + ν₁ ≤ μ := calc
    ν₀ + ν₁ ≤ μ.restrict A + μ.restrict B := add_le_add l₀ l₁
    _ = μ.restrict (A ∪ B) := (Measure.restrict_union hd hB).symm
    _ ≤ μ := Measure.restrict_le_self
  have : IsFiniteMeasure (ν₀ + ν₁) := isFiniteMeasure_of_le μ hl
  have he : ν₀ + ν₁ = μ :=
    Measure.eq_of_le_of_measure_univ_eq hl (by simpa only [Measure.add_apply] using ht)
  have z₁ : ν₁.restrict A = 0 := Measure.restrict_eq_zero.2
    (measure_mono_null (disjoint_left.1 hd) (ae_iff.1 s₁))
  have z₀ : ν₀.restrict B = 0 := Measure.restrict_eq_zero.2
    (measure_mono_null (disjoint_left.1 hd.symm) (ae_iff.1 s₀))
  constructor
  · rw [← he, Measure.restrict_add, r₀, z₁, add_zero]
  · rw [← he, Measure.restrict_add, z₀, r₁, zero_add]

theorem chart_avoids_pole (v : ValidInput) (c : ClosedCharts v) :
    (OnePoint.infty : ST3.Sphere) ∉ v.L.trace := by
  obtain ⟨N, φ, _, _, _, him, _⟩ := c.chart true
  have hn : (S08.sideDomain v.L true).Nonempty := by
    rw [← him]
    exact (Metric.nonempty_ball.2 (by norm_num : (0 : ℝ) < 1)).image _
  simpa only [S08.sideDomain, Bool.true_eq, ite_eq_left, connectedComponentIn_nonempty_iff,
    mem_compl_iff] using hn

theorem pushed_support (v : ValidInput) (c : ClosedCharts v) (s : Bool) :
    ∀ᵐ x ∂((pairDisk v s).2.1 : Measure ℂ).map (S08.closureExtension (c.e s)),
      x ∈ S08.sideDomain v.L s := by
  have hd : pairDisk v s = S04.diskState 2 (pairDisk v s).1 := by
    cases s
    · exact c.first.state
    · exact c.second.state
  have hs := diskState_area_support (pairDisk v s).1
  rw [← hd] at hs
  apply (ae_map_iff (P170.measurable_closureExtension _).aemeasurable
    (P495.sideDomain_open v.simpleLoop (chart_avoids_pole v c) s).measurableSet).2
  obtain ⟨N, φ, _, _, _, him, he⟩ := c.chart s
  filter_upwards [hs] with w hw
  change S08.closureExtension (c.e s) w ∈ S08.sideDomain v.L s
  rw [he w hw, ← him]
  exact mem_image_of_mem _ hw

#print axioms two_restrictions
#print axioms pushed_support
end CriticalFK.P904
