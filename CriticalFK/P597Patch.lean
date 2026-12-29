import CriticalFK.P597PlanDefs

/-! Compatible almost-everywhere versions admit an everywhere covariant patch. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace CriticalFK.P597
open I01

theorem patch_versions (μ ν : Measure LocalSignature) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (e : LocalSignature ≃ᵐ LocalSignature)
    (Q Q' : Kernel LocalSignature SurfaceProfiles) [IsMarkovKernel Q] [IsMarkovKernel Q']
    (h : OverlapCompatible μ ν e Q Q') :
    ∃ Z Z' : Kernel LocalSignature SurfaceProfiles,
      IsMarkovKernel Z ∧ IsMarkovKernel Z' ∧ (∀ σ, Z' (e σ) = Z σ) ∧
      (∀ᵐ σ ∂μ, Q σ = Z σ) ∧ ∀ᵐ σ ∂ν, Q' σ = Z' σ := by
  let ν₀ := ν.map e.symm
  have hμac : μ ≪ μ + ν₀ := Measure.absolutelyContinuous_of_le (by
    intro s
    simp only [Measure.add_apply]
    exact le_self_add)
  have hνac : ν₀ ≪ μ + ν₀ := Measure.absolutelyContinuous_of_le (by
    intro s
    simp only [Measure.add_apply]
    exact le_add_self)
  let S := {σ | 0 < μ.rnDeriv (μ + ν₀) σ}
  have hS : MeasurableSet S := measurableSet_lt measurable_const (Measure.measurable_rnDeriv _ _)
  let Z := Kernel.piecewise hS Q (Q'.comap e e.measurable)
  let Z' := Z.comap e.symm e.symm.measurable
  refine ⟨Z,Z',inferInstance,inferInstance,?_,?_,?_⟩
  · intro σ
    simp [Z',Kernel.comap_apply]
  · filter_upwards [Measure.rnDeriv_pos hμac] with σ hσ
    simp only [Z,Kernel.piecewise_apply,show σ ∈ S from hσ,ite_eq_left]
  · have hν : ∀ᵐ σ ∂ν₀, Q' (e σ) = Z σ := by
      have hc := (ae_add_measure_iff.mp h).2
      filter_upwards [hc,Measure.rnDeriv_pos hνac] with σ hc hσ
      by_cases hs : σ ∈ S
      · have hpos : 0 < μ.rnDeriv (μ + ν₀) σ := hs
        have heq : Q σ = Q' (e σ) :=
          hc.resolve_left hpos.ne' |>.resolve_left hσ.ne'
        simpa only [Z,Kernel.piecewise_apply,ite_eq_left hs] using heq.symm
      · simp only [Z,Kernel.piecewise_apply,ite_eq_right hs,Kernel.comap_apply]
    have hν' := ae_of_ae_map e.symm.measurable.aemeasurable hν
    filter_upwards [hν'] with σ hσ
    simpa only [MeasurableEquiv.apply_symm_apply, Z',Kernel.comap_apply] using hσ

end CriticalFK.P597
