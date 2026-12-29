import CriticalFK.P31WindowIntegrals
import CriticalFK.P31Centering

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P31

def tailError (ν : Measure JumpSpace) (r : ℝ) (skew : Bool) (δ : ℝ) (T : ℝ≥0) : ℝ :=
  ∫ z in Ioc 0 T ×ˢ {x : ℝ | δ ^ 2 < |x|},
    |tailMark δ (transportSize r skew z.2) - tailMark δ z.2| ∂ν

lemma measurable_tailError (r : ℝ) (skew : Bool) (δ : ℝ) (T : ℝ≥0) :
    Measurable (fun ν => tailError ν r skew δ T) := by
  have hf : Measurable (fun z : JumpSpace =>
      |tailMark δ (transportSize r skew z.2) - tailMark δ z.2|) :=
    (((measurable_tailMark δ).comp ((measurable_transportSize r skew).comp measurable_snd)).sub
      ((measurable_tailMark δ).comp measurable_snd)).abs
  have he : ∀ ν : Measure JumpSpace, tailError ν r skew δ T =
      (∫⁻ z in Ioc 0 T ×ˢ {x : ℝ | δ ^ 2 < |x|},
        ENNReal.ofReal |tailMark δ (transportSize r skew z.2) - tailMark δ z.2| ∂ν).toReal := by
    intro ν
    exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z => abs_nonneg _)
      hf.aestronglyMeasurable
  simp_rw [he]
  exact ENNReal.measurable_toReal.comp ((Measure.measurable_lintegral hf.ennreal_ofReal).comp
    (measurable_restrict_measure (measurableSet_Ioc.prod (measurableSet_lt measurable_const measurable_abs))))

lemma transported_tail_integrable {ν : Measure JumpSpace} {δ : ℝ} {T : ℝ≥0}
    (hi : IntegrableOn (fun z : JumpSpace => 1 + |z.2|)
      (Ioc 0 T ×ˢ {x : ℝ | δ ^ 2 < |x|}) ν) (r : Index) (skew : Bool) :
    IntegrableOn (fun z => tailMark δ (transportSize r skew z.2))
      (Ioc 0 T ×ˢ {x : ℝ | δ ^ 2 < |x|}) ν := by
  apply hi.mono' (((measurable_tailMark δ).comp
    ((measurable_transportSize r skew).comp measurable_snd)).aestronglyMeasurable)
  exact ae_of_all _ fun z => by
    rw [Real.norm_eq_abs]
    exact (tailMark_abs_le _ _).trans (transportSize_abs_le r skew z.2)

lemma tailError_limit {ν : Measure JumpSpace} {δ : ℝ} {T : ℝ≥0}
    (hi : IntegrableOn (fun z : JumpSpace => 1 + |z.2|)
      (Ioc 0 T ×ˢ {x : ℝ | δ ^ 2 < |x|}) ν)
    (hno : ∀ᵐ z ∂ν, |z.2| ≠ δ) (skew : Bool) (r : ℕ → Index)
    (hr : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 1)) :
    Tendsto (fun n => tailError ν (r n) skew δ T) atTop (𝓝 0) := by
  have h := tendsto_integral_of_dominated_convergence
    (μ := ν.restrict (Ioc 0 T ×ˢ {x : ℝ | δ ^ 2 < |x|}))
    (F := fun n z => |tailMark δ (transportSize (r n) skew z.2) - tailMark δ z.2|)
    (f := fun _ => (0 : ℝ)) (fun z => 2 * (1 + |z.2|))
    (fun n => ?_) (hi.const_mul 2) (fun n => ?_) ?_
  · simpa only [tailError, integral_zero] using h
  · exact ((((measurable_tailMark δ).comp ((measurable_transportSize (r n) skew).comp measurable_snd)).sub
      ((measurable_tailMark δ).comp measurable_snd)).abs).aestronglyMeasurable
  · exact ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_abs]
      calc
        _ ≤ |tailMark δ (transportSize (r n) skew z.2)| + |tailMark δ z.2| := abs_sub _ _
        _ ≤ (1 + |z.2|) + |z.2| := add_le_add
          ((tailMark_abs_le _ _).trans (transportSize_abs_le (r n) skew z.2)) (tailMark_abs_le _ _)
        _ ≤ 2 * (1 + |z.2|) := by linarith
  · filter_upwards [ae_restrict_of_ae hno] with z hz
    simpa only [sub_self, abs_zero] using ((tailMark_limit skew r hr hz).sub_const (tailMark δ z.2)).abs

lemma transported_cutoff_bound {ν : Measure JumpSpace} {δ : ℝ} {T : ℝ≥0}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hi : IntegrableOn (fun z : JumpSpace => 1 + |z.2|)
      (Ioc 0 T ×ˢ {x : ℝ | δ ^ 2 < |x|}) ν) (r : Index) (skew : Bool)
    {t : ℝ≥0} (ht : t ≤ T) :
    |cutoffSum (transportAtoms r skew ν) δ t - cutoffSum ν δ t| ≤
      tailError ν r skew δ T := by
  have hf := transported_tail_integrable hi r skew
  have hg := transported_tail_integrable hi criticalIndex false
  simp only [criticalIndex, transportSize_critical] at hg
  have hz : ∀ z : JumpSpace, z.2 ∉ {x : ℝ | δ ^ 2 < |x|} →
      tailMark δ (transportSize r skew z.2) = 0 := by
    intro z hz
    exact tailMark_transport_zero r skew hδ hδ1 (le_of_not_gt hz)
  have hz0 : ∀ z : JumpSpace, z.2 ∉ {x : ℝ | δ ^ 2 < |x|} → tailMark δ z.2 = 0 := by
    intro z hz
    simpa only [criticalIndex, transportSize_critical] using
      tailMark_transport_zero criticalIndex false hδ hδ1 (le_of_not_gt hz)
  rw [transported_cutoffSum, cutoffSum_eq_tail_poissonSum,
    poissonSum_window_integral (measurableSet_lt measurable_const measurable_abs) ht hz hf,
    poissonSum_window_integral (measurableSet_lt measurable_const measurable_abs) ht hz0 hg]
  exact window_integral_bound hf hg t

lemma transported_compensated_bound {ν : Measure JumpSpace} {c δ : ℝ} {T : ℝ≥0}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hi : IntegrableOn (fun z : JumpSpace => 1 + |z.2|)
      (Ioc 0 T ×ˢ {x : ℝ | δ ^ 2 < |x|}) ν) (r : Index) (skew : Bool)
    {t : ℝ≥0} (ht : t ≤ T) :
    |compensatedSum c r skew (transportAtoms r skew ν) δ t - cutoffSum ν δ t| ≤
      tailError ν r skew δ T + T * |cutoffDrift c r skew δ| := by
  have h := transported_cutoff_bound hδ hδ1 hi r skew ht
  unfold compensatedSum
  calc
    _ = |(cutoffSum (transportAtoms r skew ν) δ t - cutoffSum ν δ t) +
        t * cutoffDrift c r skew δ| := by congr 1; ring
    _ ≤ |cutoffSum (transportAtoms r skew ν) δ t - cutoffSum ν δ t| +
        |t * cutoffDrift c r skew δ| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul, abs_of_nonneg t.coe_nonneg]
      exact add_le_add h (mul_le_mul_of_nonneg_right (show (t : ℝ) ≤ T from ht) (abs_nonneg _))

end CriticalFK.P31
