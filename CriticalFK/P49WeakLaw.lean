import CriticalFK.P49WeakArea
import CriticalFK.P49LimitSelection
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical BoundedContinuousFunction
namespace CriticalFK.P49
open ST2 S01

theorem law_tendsto_of_ae_subsequence {ι Ω E : Type} [MeasurableSpace Ω]
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E] [Inhabited E]
    {P : Measure Ω} [IsProbabilityMeasure P] {l : Filter ι} [l.IsCountablyGenerated]
    {X : ι → Ω → E} {Z : Ω → E} (hX : ∀ i, AEMeasurable (X i) P)
    (hZ : AEMeasurable Z P)
    (hs : ∀ ns : ℕ → ι, Tendsto ns atTop l → ∃ ms : ℕ → ℕ,
      ∀ᵐ ω ∂P, Tendsto (fun n => X (ns (ms n)) ω) atTop (𝓝 (Z ω))) :
    Tendsto (fun i => probabilityVersion (P.map (X i))) l
      (𝓝 (probabilityVersion (P.map Z))) := by
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨ms, hm⟩ := hs ns hns
  refine ⟨ms, ?_⟩
  have hd := tendstoInDistribution_of_ae_tendsto (fun n => hX (ns (ms n))) hZ hm
  have he (i : ι) : probabilityVersion (P.map (X i)) =
      (⟨P.map (X i), (Measure.isProbabilityMeasure_map_iff (hX i)).2 inferInstance⟩ :
        ProbabilityMeasure E) := by
    apply Subtype.ext
    exact probabilityVersion_exact _ ((Measure.isProbabilityMeasure_map_iff (hX i)).2 inferInstance)
  have hz : probabilityVersion (P.map Z) =
      (⟨P.map Z, (Measure.isProbabilityMeasure_map_iff hZ).2 inferInstance⟩ :
        ProbabilityMeasure E) := by
    apply Subtype.ext
    exact probabilityVersion_exact _ ((Measure.isProbabilityMeasure_map_iff hZ).2 inferInstance)
  simpa only [he, hz] using hd.tendsto

theorem unweighted_stateLaw_tendsto (h : S01.U2_4_Scalar) :
    Tendsto (fun γ => probabilityVersion (shapeLaw.map (subcriticalCylinderState γ)))
      (𝓝[<] (2 : ℝ)) (𝓝 (probabilityVersion (shapeLaw.map criticalCylinderState))) := by
  apply law_tendsto_of_ae_subsequence subcriticalCylinderState_measurable h.1
  intro γ hγ
  obtain ⟨ms, _, hm⟩ := scalar_common_subsequence h hγ
  exact ⟨ms, hm⟩

theorem QGamma_tendsto : Tendsto QGamma (𝓝[<] (2 : ℝ)) (𝓝 2) := by
  have h : Tendsto (id : ℝ → ℝ) (𝓝[<] (2 : ℝ)) (𝓝 2) := nhdsWithin_le_nhds
  change Tendsto (fun γ : ℝ => 2 / γ + γ / 2) _ _
  simpa [show (1 : ℝ) + 1 = 2 from by norm_num] using
    ((tendsto_const_nhds (x := (2 : ℝ))).div h (by norm_num : (2 : ℝ) ≠ 0)).add
      (h.div_const 2)

theorem charged_stateLaw_tendsto (h : S01.U2_4_Scalar) :
    Tendsto (fun γ => probabilityVersion
      (shapeLaw.map (fun ω => (QGamma γ, subcriticalCylinderState γ ω))))
      (𝓝[<] (2 : ℝ)) (𝓝 (probabilityVersion
        (shapeLaw.map (fun ω => ((2 : ℝ), criticalCylinderState ω))))) := by
  apply law_tendsto_of_ae_subsequence
    (fun γ => aemeasurable_const.prodMk (subcriticalCylinderState_measurable γ))
    (aemeasurable_const.prodMk h.1)
  intro γ hγ
  obtain ⟨ms, hms, hm⟩ := scalar_common_subsequence h hγ
  refine ⟨ms, hm.mono fun ω hω => ?_⟩
  exact (QGamma_tendsto.comp (hγ.comp hms.tendsto_atTop)).prodMk_nhds hω

end CriticalFK.P49
