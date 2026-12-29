import CriticalFK.P30Flow
import CriticalFK.S15StatementsBudgets

/-! P327: the open-set square-root bound yields finite, nonzero, absolutely
continuous traffic, without assuming rectifiability in advance. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P327
open S15

theorem sqrt_iInf {ι : Sort*} (f : ι → ℝ≥0∞) :
    (⨅ i, f i) ^ (1/2 : ℝ) = ⨅ i, (f i) ^ (1/2 : ℝ) :=
  (ENNReal.orderIsoRpow (1/2) (by norm_num)).map_iInf f

/-- Outer regularity extends the square-root bound even to arbitrary sets. -/
theorem sqrt_bound_all (ν : Measure ℂ) {C : ℝ} (hC : 0 < C)
    (h : ∀ U : Set ℂ, IsOpen U → ν U ≤ ENNReal.ofReal C * (volume U) ^ (1/2 : ℝ))
    (A : Set ℂ) : ν A ≤ ENNReal.ofReal C * (volume A) ^ (1/2 : ℝ) := by
  rw [A.measure_eq_iInf_isOpen volume]
  simp only [sqrt_iInf, ENNReal.mul_iInf_of_ne
    (ENNReal.ofReal_pos.mpr hC).ne' ENNReal.ofReal_ne_top]
  exact le_iInf fun U => le_iInf fun hAU => le_iInf fun hU => (measure_mono hAU).trans (h U hU)

/-- The general occupation criterion, with no skeleton hypotheses. -/
theorem U8_5_occupation_criterion_of : S15.U8_5_occupation_criterion := by
  intro Q K δ C hK hQ hδ hC hb
  have := hQ.1
  have hclosed : IsClosed {γ : Curve ℂ | range γ ⊆ K ∧
      δ ≤ dist (γ ⟨0, by norm_num⟩) (γ ⟨1, by norm_num⟩)} := by
    have hr : IsClosed {γ : Curve ℂ | range γ ⊆ K} := by
      simp only [range_subset_iff, ofPred_forall]
      exact isClosed_iInter fun t => hK.isClosed.preimage (continuous_eval_const t)
    exact hr.inter (isClosed_le continuous_const
      ((continuous_eval_const _).dist (continuous_eval_const _)))
  have hae : ∀ᵐ γ : Curve ℂ ∂Q, range γ ⊆ K ∧
      δ ≤ dist (γ ⟨0, by norm_num⟩) (γ ⟨1, by norm_num⟩) :=
    (mem_ae_iff_prob_eq_one hclosed.measurableSet).2 hQ.2
  obtain ⟨U, hKU, hU, hvol⟩ := hK.exists_open_superset_measure_lt_top (volume : Measure ℂ)
  have heq : (fun γ : Curve ℂ => arcMeasure γ univ) =ᵐ[Q] fun γ => arcMeasure γ U := by
    filter_upwards [hae] with γ hγ
    have hz := P30.arcMeasure_compl_of_open_part γ (fun t _ _ => hKU (hγ.1 (mem_range_self t)))
    have hadd := measure_add_measure_compl hU.measurableSet (μ := arcMeasure γ)
    simpa only [hz, add_zero] using hadd.symm
  have htotal : (∫⁻ γ, eVariationOn γ univ ∂Q) < ∞ := by
    calc
      (∫⁻ γ, eVariationOn γ univ ∂Q) = ∫⁻ γ, arcMeasure γ univ ∂Q := by
        simp only [P30.arcMeasure_univ_eq]
      _ = ∫⁻ γ, arcMeasure γ U ∂Q := lintegral_congr_ae heq
      _ ≤ ENNReal.ofReal C * (volume U) ^ (1/2 : ℝ) := hb U hU
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hvol.ne)
  have hrect : ∀ᵐ γ : Curve ℂ ∂Q, eVariationOn γ univ < ∞ :=
    ae_lt_top (P30.measurable_variation univ) htotal.ne
  have hm := P30.aemeasurable_arcMeasure Q hrect
  have ht : traffic Q univ = ∫⁻ γ, eVariationOn γ univ ∂Q := by
    rw [traffic, Measure.bind_apply MeasurableSet.univ hm]
    simp only [P30.arcMeasure_univ_eq]
  have hbound := sqrt_bound_all (traffic Q) hC (fun U hU => by
    rw [traffic, Measure.bind_apply hU.measurableSet hm]
    exact hb U hU)
  refine ⟨⟨by rwa [ht]⟩, ?_, ?_, hrect, fun A _ => hbound A⟩
  · intro A hA
    apply le_antisymm _ bot_le
    change traffic Q A ≤ 0
    simpa only [hA, ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ) < 1/2), mul_zero]
      using hbound A
  · have hlower : ENNReal.ofReal δ ≤ ∫⁻ γ, eVariationOn γ univ ∂Q := by
      calc
        ENNReal.ofReal δ = ∫⁻ _ : Curve ℂ, ENNReal.ofReal δ ∂Q := by simp
        _ ≤ ∫⁻ γ, eVariationOn γ univ ∂Q := by
          apply lintegral_mono_ae
          filter_upwards [hae] with γ hγ
          exact (ENNReal.ofReal_le_ofReal hγ.2).trans
            (by simpa only [edist_dist] using
              (eVariationOn.edist_le γ (mem_univ (⟨0, by norm_num⟩ : Time))
                (mem_univ (⟨1, by norm_num⟩ : Time))))
    rw [ht]
    exact (ENNReal.ofReal_pos.mpr hδ).trans_le hlower

end CriticalFK.P327

#print axioms CriticalFK.P327.U8_5_occupation_criterion_of
