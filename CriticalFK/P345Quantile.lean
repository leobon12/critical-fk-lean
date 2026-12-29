import CriticalFK.S15StatementsPrototype
import MoT.S33P1E
import IGBlueprint.Lib.N27_1Limsup

/-! P345: positive lower quantiles, including atoms, and the small-event limsup. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P345
open S15

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {Z : Ω → ℝ≥0∞}

/-- Pass to the ordinary real distribution only on the a.e. finite branch. -/
theorem real_distribution (hZ : Measurable Z)
    (hpos : ∀ᵐ ω ∂P, 0 < Z ω ∧ Z ω < ∞) (t : ℝ) :
    (P.map (fun ω => (Z ω).toReal)) (Iic t) =
      P {ω | Z ω ≤ ENNReal.ofReal t} := by
  rw [Measure.map_apply hZ.ennreal_toReal measurableSet_Iic]
  apply measure_congr
  filter_upwards [hpos] with ω hω
  change ((Z ω).toReal ≤ t) = (Z ω ≤ ENNReal.ofReal t)
  apply propext
  by_cases ht : 0 ≤ t
  · rw [← ENNReal.ofReal_toReal hω.2.ne,
      ENNReal.ofReal_le_ofReal_iff ht, ENNReal.toReal_ofReal (ENNReal.toReal_nonneg)]
  · have ht' : t < 0 := lt_of_not_ge ht
    rw [ENNReal.ofReal_of_nonpos ht'.le]
    simp only [nonpos_iff_eq_zero]
    exact iff_of_false (not_le_of_gt (ht'.trans (ENNReal.toReal_pos_iff.mpr hω)))
      hω.1.ne'

/-- The CDF is zero on the nonpositive half-line. -/
theorem nonpositive_cdf (hpos : ∀ᵐ ω ∂P, 0 < Z ω ∧ Z ω < ∞)
    {t : ℝ} (ht : t ≤ 0) : P {ω | Z ω ≤ ENNReal.ofReal t} = 0 := by
  rw [ENNReal.ofReal_of_nonpos ht]
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [hpos] with ω hω using not_le_of_gt hω.1

/-- Identification with the general finite-measure quantile. -/
theorem lowerQuantile_eq_quant (hZ : Measurable Z)
    (hpos : ∀ᵐ ω ∂P, 0 < Z ω ∧ Z ω < ∞) {ε : ℝ} (hε : 0 < ε) :
    lowerQuantile P Z ε = MoT.S33P1.quant (P.map (fun ω => (Z ω).toReal)) ε := by
  unfold lowerQuantile MoT.S33P1.quant
  congr 1
  ext t
  simp only [mem_ofPred_eq]
  rw [real_distribution hZ hpos t]
  refine and_iff_right_of_imp fun ht => ?_
  by_contra hn
  rw [nonpositive_cdf hpos (le_of_not_gt hn)] at ht
  exact (ENNReal.ofReal_pos.mpr hε).not_ge ht

variable [IsProbabilityMeasure P]

/-- The exact quantile/CDF equivalence; no atomlessness is required. -/
theorem lowerQuantile_le_iff (hZ : Measurable Z)
    (hpos : ∀ᵐ ω ∂P, 0 < Z ω ∧ Z ω < ∞)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (t : ℝ) :
    lowerQuantile P Z ε ≤ t ↔ ENNReal.ofReal ε ≤ P {ω | Z ω ≤ ENNReal.ofReal t} := by
  rw [lowerQuantile_eq_quant hZ hpos hε, MoT.S33P1.quant_le hε,
    real_distribution hZ hpos]
  simpa using (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hε1

theorem lowerQuantile_pos (hZ : Measurable Z)
    (hpos : ∀ᵐ ω ∂P, 0 < Z ω ∧ Z ω < ∞)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) : 0 < lowerQuantile P Z ε := by
  by_contra hn
  have h := (lowerQuantile_le_iff hZ hpos hε hε1 0).mp (le_of_not_gt hn)
  rw [nonpositive_cdf hpos le_rfl] at h
  exact (ENNReal.ofReal_pos.mpr hε).not_ge h

theorem lowerQuantile_mono (hZ : Measurable Z)
    (hpos : ∀ᵐ ω ∂P, 0 < Z ω ∧ Z ω < ∞)
    {ε ε' : ℝ} (hε : 0 < ε) (hεε' : ε ≤ ε') (hε'1 : ε' < 1) :
    lowerQuantile P Z ε ≤ lowerQuantile P Z ε' := by
  apply (lowerQuantile_le_iff hZ hpos hε (hεε'.trans_lt hε'1) _).mpr
  exact (ENNReal.ofReal_le_ofReal hεε').trans
    ((lowerQuantile_le_iff hZ hpos (hε.trans_le hεε') hε'1 _).mp le_rfl)

theorem quantile_slack (hZ : Measurable Z)
    (hpos : ∀ᵐ ω ∂P, 0 < Z ω ∧ Z ω < ∞)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1/4) :
    ENNReal.ofReal (1 - 2*ε) ≤
      P {ω | ENNReal.ofReal (lowerQuantile P Z ε / 2) ≤ Z ω} ∧
    ENNReal.ofReal (ε/2) ≤
      P {ω | Z ω ≤ ENNReal.ofReal (2 * lowerQuantile P Z ε)} := by
  have hεone : ε < 1 := by linarith
  have hb := lowerQuantile_pos hZ hpos hε hεone
  constructor
  · have hsmall : P {ω | Z ω ≤ ENNReal.ofReal (lowerQuantile P Z ε / 2)} <
        ENNReal.ofReal ε := by
      apply lt_of_not_ge
      intro h
      have := (lowerQuantile_le_iff hZ hpos hε hεone _).mpr h
      linarith
    have hlt : P {ω | Z ω < ENNReal.ofReal (lowerQuantile P Z ε / 2)} ≤
        ENNReal.ofReal ε :=
      (measure_mono (show {ω | Z ω < ENNReal.ofReal (lowerQuantile P Z ε / 2)} ⊆
        {ω | Z ω ≤ ENNReal.ofReal (lowerQuantile P Z ε / 2)} from
          fun ω (h : Z ω < ENNReal.ofReal (lowerQuantile P Z ε / 2)) => le_of_lt h)).trans hsmall.le
    have heq : {ω | ENNReal.ofReal (lowerQuantile P Z ε / 2) ≤ Z ω} =
        {ω | Z ω < ENNReal.ofReal (lowerQuantile P Z ε / 2)}ᶜ := by
      ext ω; simp
    rw [heq, measure_compl (measurableSet_lt hZ measurable_const) (measure_ne_top _ _),
      measure_univ, ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one]
    exact tsub_le_tsub_left
      (hlt.trans (ENNReal.ofReal_le_ofReal (by linarith))) 1
  · apply (ENNReal.ofReal_le_ofReal (show ε / 2 ≤ ε by linarith)).trans
    apply (lowerQuantile_le_iff hZ hpos hε hεone _).mp
    linarith

/-- Both canonical slack inequalities and the positive-probability limsup event. -/
theorem D8_3_quantile_of : S15.D8_3_quantile := by
  intro Ω _ P _ Z hZ hpos
  refine ⟨fun j ε hε hε1 => lowerQuantile_pos (hZ j) (hpos j) hε hε1,
    fun j ε ε' hε hεε' hε'1 => lowerQuantile_mono (hZ j) (hpos j) hε hεε' hε'1, ?_⟩
  intro ε hε hε1
  have hs := fun j => quantile_slack (hZ j) (hpos j) hε hε1
  refine ⟨hs, ?_⟩
  have hlim := IGBlueprint.Lib.N27_1.le_measure_limsup
    (fun j => measurableSet_le (hZ j) measurable_const) (fun j => (hs j).2)
  simpa only [infinitelyOften, limsup_eq_iInf_iSup_of_nat, iSup_eq_iUnion, iInf_eq_iInter] using hlim

#print axioms D8_3_quantile_of
end CriticalFK.P345
