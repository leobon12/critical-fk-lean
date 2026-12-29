import CriticalFK.P31PastReadout
import MoT.S27F2A

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P31

lemma poissonFiltration_future_mean {Ω : Type*} [MeasurableSpace Ω]
    {N : Ω → Measure JumpSpace} {P : Measure Ω}
    {M : Measure JumpSpace} [SigmaFinite M] (hN : MoT.Lev.IsPoisson N M P)
    (hm : Measurable N) (t : ℝ≥0) {A : Set Ω}
    (hA : MeasurableSet[poissonFiltration N P t] A)
    {X : Ω → ℝ≥0∞} (hX : Measurable X) {F : Measure JumpSpace → ℝ≥0∞}
    (hF : Measurable F) (he : (fun ω => F (futureAtoms t (N ω))) =ᵐ[P] X) :
    ∫⁻ ω in A, X ω ∂P = P A * ∫⁻ ω, X ω ∂P := by
  have hi := poissonFiltration_indep hN hm t hF he
  have hmA := (poissonFiltration N P).le t _ hA
  have hm1 : @Measurable Ω ℝ≥0∞ (poissonFiltration N P t) _ (fun _ => 1) := measurable_const
  have h := lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
    ((poissonFiltration N P).le t) hX.comap_le hi
    (hm1.indicator hA)
    (Measurable.of_comap_le le_rfl : Measurable[MeasurableSpace.comap X inferInstance] X)
  have heq : (fun ω => A.indicator (fun _ => (1 : ℝ≥0∞)) ω * X ω) = A.indicator X := by
    funext ω
    by_cases hω : ω ∈ A <;> simp [hω]
  rw [heq, lintegral_indicator hmA] at h
  simpa only [lintegral_indicator hmA, setLIntegral_one] using h

theorem transported_predictable_compensation {Ω : Type*} [MeasurableSpace Ω]
    {N : Ω → Measure JumpSpace} {P : Measure Ω} {c : ℝ}
    (hc : 0 ≤ c) (r : Index) (skew : Bool)
    (hN : MoT.Lev.IsPoisson N (intensity c 1 false) P) (hm : Measurable N) :
    PredictableCompensation P (poissonFiltration N P) (levyMeasure c r skew)
      (fun ω => transportAtoms r skew (N ω)) := by
  have := MoT.POIA.isProbabilityMeasure hN
  have hN' := transport_poisson hc r skew hN
  have hm' := (measurable_transportAtoms r skew).comp hm
  have hind : ∀ t A, MeasurableSet[poissonFiltration N P t] A →
      ∀ B, MeasurableSet B → B ⊆ Ioi t ×ˢ univ → intensity c r skew B ≠ ⊤ →
        ∫⁻ ω in A, transportAtoms r skew (N ω) B ∂P = P A * intensity c r skew B := by
    intro t A hA B hB hBt hfin
    have he : (fun ω => transportAtoms r skew (futureAtoms t (N ω)) B) =ᵐ[P]
        (fun ω => transportAtoms r skew (N ω) B) := Eventually.of_forall fun ω => by
      dsimp only [futureAtoms]
      rw [transportAtoms_time_restrict _ _ _ measurableSet_Ioi,
        Measure.restrict_apply hB, inter_eq_left.mpr hBt]
    have h := poissonFiltration_future_mean hN hm t hA
      (X := fun ω => transportAtoms r skew (N ω) B)
      ((Measure.measurable_coe hB).comp hm')
      (F := fun ν => transportAtoms r skew ν B)
      ((Measure.measurable_coe hB).comp (measurable_transportAtoms r skew)) he
    rw [h, MoT.POIA.mean_set hN' hB hfin]
  intro F hF
  have h0 : intensity c r skew ({0} ×ˢ univ) = 0 := by
    rw [intensity, Measure.prod_prod, MoT.Pf.S27_F1.leb_singleton_zero, zero_mul]
  rw [MoT.S27F2.compensation hN' hm'.aemeasurable h0 hind hF]
  apply lintegral_congr
  intro ω
  apply lintegral_prod _
  have hF' : Measurable F := hF.mono (sup_le_sup
    (MeasurableSpace.comap_mono (MoT.S27F2.predictable_le (poissonFiltration N P))) le_rfl) le_rfl
  exact (hF'.comp (by fun_prop : Measurable fun z : JumpSpace => ((z.1, ω), z.2))).aemeasurable

end CriticalFK.P31
