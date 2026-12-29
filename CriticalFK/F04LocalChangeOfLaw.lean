import CriticalFK.F04HarmonicSampling

/-! # Actual probability laws weighted by the compactly stopped harmonic function. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.F04.Localization

def localWeight (z : ℝ × ℝ) (a b : ℝ) (T : ℝ≥0) (w : CadlagPath) : ℝ :=
  (killedPower 2 z)⁻¹ * killedPower 2 (z + w.val (boxExit z a b T w))

def localLaw (P : Measure CadlagPath) (z : ℝ × ℝ) (a b : ℝ) (T : ℝ≥0) : Measure CadlagPath :=
  P.withDensity (fun w => ENNReal.ofReal (localWeight z a b T w))

lemma killedPower_pos (k : ℕ) {z : ℝ × ℝ} (hz : z ∈ positiveQuadrant) :
    0 < killedPower k z := by
  rw [killedPower, if_pos hz]
  exact inv_pos.mpr (pow_pos (add_pos hz.1 hz.2) k)

lemma localWeight_nonneg (z : ℝ × ℝ) (a b : ℝ) (T : ℝ≥0) (w : CadlagPath) :
    0 ≤ localWeight z a b T w :=
  mul_nonneg (inv_nonneg.mpr (killedPower_nonneg 2 z)) (killedPower_nonneg 2 _)

lemma measurable_localWeight {P : Measure CadlagPath} (hP : IsCauchyPairLaw P)
    (z : ℝ × ℝ) (a b : ℝ) (T : ℝ≥0) : Measurable (localWeight z a b T) := by
  have hm := measurable_boxExit (Markov.raw_increment_filtration hP) z a b T
  exact measurable_const.mul ((measurable_killedPower 2).comp
    (measurable_const.add (measurable_cadlag_evaluation.comp (measurable_id.prodMk hm))))

theorem integrable_stopped_power {P : Measure CadlagPath} (hP : IsCauchyPairLaw P)
    {a b : ℝ} (ha : 0 < a) {z : ℝ × ℝ} (hz : z ∈ Icc a b ×ˢ Icc a b)
    (T : ℝ≥0) (k : ℕ) : Integrable (fun w => killedPower k (z + w.val (boxExit z a b T w))) P := by
  letI := hP.1
  have hm := measurable_boxExit (Markov.raw_increment_filtration hP) z a b T
  have hv : Measurable (fun w : CadlagPath => killedPower k (z + w.val (boxExit z a b T w))) :=
    (measurable_killedPower k).comp
    (measurable_const.add (measurable_cadlag_evaluation.comp (measurable_id.prodMk hm)))
  apply (integrable_const ((a ^ k)⁻¹)).mono' hv.aestronglyMeasurable
  exact (raw_killedPower_stopped_bound hP ha hz T k).mono fun w hw => hw _ le_rfl

theorem integral_localWeight {P : Measure CadlagPath} (hP : IsCauchyPairLaw P)
    {a b : ℝ} (ha : 0 < a) {z : ℝ × ℝ} (hz : z ∈ Icc a b ×ˢ Icc a b) (T : ℝ≥0) :
    (∫ w, localWeight z a b T w ∂P) = 1 := by
  simp only [localWeight]
  rw [integral_const_mul, boxExit_harmonic_mean hP ha hz T,
    inv_mul_cancel₀ (killedPower_pos 2 ⟨ha.trans_le hz.1.1, ha.trans_le hz.2.1⟩).ne']

theorem localLaw_probability {P : Measure CadlagPath} (hP : IsCauchyPairLaw P)
    {a b : ℝ} (ha : 0 < a) {z : ℝ × ℝ} (hz : z ∈ Icc a b ×ˢ Icc a b) (T : ℝ≥0) :
    IsProbabilityMeasure (localLaw P z a b T) := by
  have hi : Integrable (localWeight z a b T) P :=
    (integrable_stopped_power hP ha hz T 2).const_mul _
  constructor
  rw [localLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (localWeight_nonneg z a b T)),
    integral_localWeight hP ha hz T, ENNReal.ofReal_one]

theorem localLaw_absolutelyContinuous (P : Measure CadlagPath) (z : ℝ × ℝ)
    (a b : ℝ) (T : ℝ≥0) : localLaw P z a b T ≪ P := withDensity_absolutelyContinuous _ _

theorem localLaw_terminal_positive {P : Measure CadlagPath} (hP : IsCauchyPairLaw P)
    (z : ℝ × ℝ) (a b : ℝ) (T : ℝ≥0) :
    ∀ᵐ w ∂localLaw P z a b T, z + w.val (boxExit z a b T w) ∈ positiveQuadrant := by
  rw [localLaw, ae_withDensity_iff (measurable_localWeight hP z a b T).ennreal_ofReal]
  exact ae_of_all _ fun w hw => by
    by_contra hn
    apply hw
    simp [localWeight, killedPower, hn]

#print axioms localLaw_probability
#print axioms localLaw_terminal_positive

end CriticalFK.F04.Localization
