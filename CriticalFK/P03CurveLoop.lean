import CriticalFK.P03Definitions

noncomputable section
open Set Filter Topology unitInterval
open LQGMetric.MetricGeometry
namespace CriticalFK.P03

/-- Retain equality of traces in affine reparametrization. -/
theorem path_of_curve_range {X : Type*} [PseudoEMetricSpace X]
    {P : ℝ → X} {a b : ℝ} (hab : a ≤ b) (hP : ContinuousOn P (Icc a b)) :
    ∃ γ : Path (P a) (P b), pathLength γ = curveLength P a b ∧ range γ = P '' Icc a b := by
  let φ : ℝ → ℝ := fun t => a + t * (b - a)
  have hφmono : Monotone φ := fun s t hst => by
    dsimp [φ]; nlinarith [sub_nonneg.2 hab]
  have hφmaps : ∀ t : I, φ t ∈ Icc a b := fun t =>
    ⟨by dsimp [φ]; nlinarith [t.2.1, sub_nonneg.2 hab],
      by dsimp [φ]; nlinarith [t.2.2, sub_nonneg.2 hab]⟩
  let γ : Path (P a) (P b) :=
    { toFun := fun t => P (φ t)
      continuous_toFun := hP.comp_continuous (by fun_prop) hφmaps
      source' := by simp [φ]
      target' := by simp [φ] }
  refine ⟨γ, ?_, ?_⟩
  · unfold pathLength
    rw [curveLength_congr (Q := P ∘ φ) (fun t ht => by simp [γ, Path.extend_apply _ ht])]
    rw [curveLength_comp_of_continuousOn_monotoneOn _ zero_le_one (by fun_prop)
      (hφmono.monotoneOn _)]
    simp [φ]
  · apply Subset.antisymm
    · rintro _ ⟨t, rfl⟩
      exact ⟨φ t, hφmaps t, rfl⟩
    · rintro _ ⟨t, ht, rfl⟩
      have ht' : t ∈ Icc (φ 0) (φ 1) := by simpa [φ] using ht
      obtain ⟨s, hs, hst⟩ := intermediate_value_Icc zero_le_one
        (show ContinuousOn φ (Icc 0 1) by fun_prop) ht'
      exact ⟨⟨s, hs⟩, congrArg P hst⟩

/-- Traversing a trace and retracing it closes the curve at twice its length.
Only separation of the trace is used; the resulting parametrization may have
zero winding number and is not claimed to be simple. -/
theorem closed_curve_from_trace {X : Type*} [PseudoEMetricSpace X]
    {P : ℝ → X} {a b : ℝ} (hab : a ≤ b) (hP : ContinuousOn P (Icc a b)) :
    ∃ z : X, ∃ β : Path z z,
      pathLength β = curveLength P a b + curveLength P a b ∧ range β = P '' Icc a b := by
  obtain ⟨γ, hγ, hr⟩ := path_of_curve_range hab hP
  refine ⟨P a, γ.trans γ.symm, ?_, ?_⟩
  · rw [pathLength_trans, pathLength_symm, hγ]
  · rw [Path.trans_range, Path.symm_range, union_self, hr]

end CriticalFK.P03
