import CriticalFK.P597PlanDefs
import CriticalFK.P314Scales
import CriticalFK.P314Kernels

noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P597
open I01

lemma probability_of_weak {E : Type} [TopologicalSpace E] [MeasurableSpace E]
    {μ : ℕ → Measure E} {ν : Measure E} (hp : ∀ j, IsProbabilityMeasure (μ j))
    (h : S03.WeakLimit μ ν) : IsProbabilityMeasure ν := by
  let := h.2.1
  let := hp
  have h1 := h.2.2 (BoundedContinuousFunction.const E (1 : ℝ))
  simp only [BoundedContinuousFunction.const_apply, integral_const, smul_eq_mul,
    mul_one, probReal_univ] at h1
  have h2 := tendsto_nhds_unique h1 tendsto_const_nhds
  exact ⟨by rw [← ENNReal.toReal_eq_one_iff]; exact h2⟩

lemma surface_scale_tendsto {Ω : Type} [MeasurableSpace Ω] (κ : SurfaceKind)
    (x : RawSurfaceData Ω) (h : IsSurface κ x) : Tendsto x.primary.scale atTop atTop := by
  cases κ with
  | free => exact h.1.1.1.1
  | unit n =>
    rw [h.1.2.1]
    have ht : Tendsto (fun j => S03.B (n j + 1)) atTop atTop :=
      P70.B_tendsto.comp (tendsto_add_atTop_nat 1 |>.comp h.1.1)
    exact tendsto_atTop_mono (fun j => le_max_right 2 (S03.B (n j + 1))) ht

lemma reference_of_normalized (old new : Measure Pair) (r : ℝ) (hr : 0 < r)
    (hp : IsProbabilityMeasure old) (w : BlockParameter → ℝ) (hw : Measurable w)
    (hpos : ∀ᵐ s ∂old.fst, 0 < w s)
    (hmass : (∫⁻ s, ENNReal.ofReal (w s) ∂old.fst) = 1)
    (heq : new = (old.withDensity (fun z => ENNReal.ofReal (w z.1))).map
      (fun z => (convertParameter r z.1,convertPayload r z.2))) :
    S13.L7_21_reference old new (parameterEquiv r hr) (payloadEquiv r hr) := by
  let := hp
  have hfull : (∫⁻ z, ENNReal.ofReal (w z.1) ∂old) = 1 := by
    rw [← lintegral_map hw.ennreal_ofReal measurable_fst]
    exact hmass
  have hwd : IsProbabilityMeasure (old.withDensity (fun z => ENNReal.ofReal (w z.1))) :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hfull]⟩
  have hn : IsProbabilityMeasure new := by
    rw [heq]
    exact (Measure.isProbabilityMeasure_map_iff
      (((measurable_convertParameter r hr).comp measurable_fst).prodMk
        ((measurable_convertPayload r hr).comp measurable_snd)).aemeasurable).2 hwd
  refine ⟨hp,hn,fun s => ENNReal.ofReal (w s),hw.ennreal_ofReal,?_,?_,?_,?_⟩
  · filter_upwards [hpos] with s hs
    exact ⟨ENNReal.ofReal_pos.mpr hs, ENNReal.ofReal_lt_top⟩
  · simp [hmass]
  · simp [hmass]
  · change new = (F08.tilt old (fun z => ENNReal.ofReal (w z.1))).map
      (fun z => (convertParameter r z.1,convertPayload r z.2))
    rw [F08.tilt, hfull, inv_one, one_smul]
    exact heq

end CriticalFK.P597
