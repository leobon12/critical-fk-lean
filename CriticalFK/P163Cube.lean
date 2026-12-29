import CriticalFK.S03DefsUnits
import InteractingSLE.Spec.Supplement.Aux4EntranceConv
import Mathlib.MeasureTheory.Measure.Prokhorov

/-! Compact observation vectors: mixed moments imply weak convergence. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal BoundedContinuousFunction
namespace CriticalFK.P163
open InteractingSLE.Supp12.Aux4

theorem cube_weak_of_moments {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : ℕ → Measure (cubeI ι)} {ν : Measure (cubeI ι)}
    [∀ n, IsProbabilityMeasure (μ n)] [IsProbabilityMeasure ν]
    (hm : ∀ k : ι → ℕ, Tendsto
      (fun n => ∫ x, ∏ i, (x : ι → ℝ) i ^ k i ∂μ n) atTop
      (𝓝 (∫ x, ∏ i, (x : ι → ℝ) i ^ k i ∂ν))) :
    S03.WeakLimit μ ν := by
  have hc : IsCompact (cubeI ι) := by
    simpa only [cubeI, Set.pi, mem_univ, forall_true_left] using
      (isCompact_univ_pi (fun _ : ι => isCompact_Icc (a := (0 : ℝ)) (b := 1)))
  letI : CompactSpace (cubeI ι) := isCompact_iff_compactSpace.mp hc
  let p : ℕ → ProbabilityMeasure (cubeI ι) := fun n => ⟨μ n, inferInstance⟩
  let q : ProbabilityMeasure (cubeI ι) := ⟨ν, inferInstance⟩
  have hp : Tendsto p atTop (𝓝 q) := by
    refine tendsto_of_subseq_tendsto fun ns hns => ?_
    obtain ⟨r, ms, hms, hr⟩ := CompactSpace.tendsto_subseq (p ∘ ns)
    have he : r = q := by
      apply ProbabilityMeasure.toMeasure_injective
      change (r : Measure (cubeI ι)) = ν
      rw [← Measure.map_id (μ := (r : Measure (cubeI ι))), ← Measure.map_id (μ := ν)]
      refine map_eq_of_moments (P₁ := (r : Measure (cubeI ι))) (P₂ := ν)
        (X₁ := id) (X₂ := id) measurable_id measurable_id (fun k => ?_)
      let F : cubeI ι →ᵇ ℝ := ∏ i, (coordI i) ^ k i
      have hF : ∀ x : cubeI ι, F x = ∏ i, (x : ι → ℝ) i ^ k i := by
        intro x
        simp [F, coordI_apply]
      have h₁ := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hr) F
      have h₂ := (hm k).comp (hns.comp hms.tendsto_atTop)
      simp only [hF, Function.comp_apply, p, ProbabilityMeasure.coe_mk] at h₁
      exact tendsto_nhds_unique h₁ h₂
    exact ⟨ms, he ▸ hr⟩
  exact ⟨fun _ => inferInstance, inferInstance,
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hp⟩

#print axioms cube_weak_of_moments
end CriticalFK.P163
