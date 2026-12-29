import CriticalFK.P618Tail
import CriticalFK.P618Next
import CriticalFK.S49Statements3

/-! P618, the second statement: the loops around 0 in the plane. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace CriticalFK.P618
open ST3 (LoopCollection Loop Occurrence occurrenceLoop)
open S08 (ChainShape chainCampbell chainShapeLaw chainIntensity)

theorem E4_chain_of (h1 : S43.U6_1a) (h2 : S43.WholePlane) (h3 : S43.WholePlaneMobius) (h4 : S49.LoopNames) (h5 : S49.E1_loops) :
    S49.E4_chain := by
  set M := chainCampbell S49.whole with hMdef
  have hI : M strip = ENNReal.ofReal (1 / Real.pi ^ 2) := strip_mass h1 h2 h3 h4 h5
  have hpi : (0 : ℝ) < 1 / Real.pi ^ 2 := by positivity
  have hI0 : M strip ≠ 0 := by rw [hI]; exact (ENNReal.ofReal_pos.2 hpi).ne'
  have hIt : M strip ≠ ⊤ := by rw [hI]; exact ENNReal.ofReal_ne_top
  set Q := (M.restrict strip).map Prod.snd with hQ
  have hs : chainShapeLaw S49.whole = (M strip)⁻¹ • Q := by
    show ((M.restrict strip) univ)⁻¹ • Q = _
    rw [Measure.restrict_apply_univ]
  have hQu : Q univ = M strip := by
    rw [hQ, Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ]
  have hQf : IsFiniteMeasure Q := ⟨by rw [hQu]; exact hIt.lt_top⟩
  -- almost sure properties
  have hae : ∀ᵐ x ∂M, 0 ≤ x.2.2.1 ∧ 0 < x.2.2.2 := by
    have f1 : Measurable fun x : ℝ × ChainShape => x.2.2.1 := by fun_prop
    have f2 : Measurable fun x : ℝ × ChainShape => x.2.2.2 := by fun_prop
    have hms : MeasurableSet {x : ℝ × ChainShape | 0 ≤ x.2.2.1 ∧ 0 < x.2.2.2} :=
      (measurableSet_le measurable_const f1).inter (measurableSet_lt measurable_const f2)
    rw [ae_iff, show {x : ℝ × ChainShape | ¬(0 ≤ x.2.2.1 ∧ 0 < x.2.2.2)} = {x : ℝ × ChainShape | 0 ≤ x.2.2.1 ∧ 0 < x.2.2.2}ᶜ from rfl,
      ← lintegral_indicator_one hms.compl, hMdef, campbell_int _ (measurable_one.indicator hms.compl)]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [drop_pos h1 h2 h3 h4 h5] with Γ hΓ
    refine ENNReal.tsum_eq_zero.2 fun i => ?_
    split_ifs with hi
    · refine indicator_of_notMem (s := {x : ℝ × ChainShape | 0 ≤ x.2.2.1 ∧ 0 < x.2.2.2}ᶜ) (notMem_compl_iff.2 ⟨?_, hΓ i hi⟩) _
      refine Real.sSup_nonneg ?_
      rintro _ ⟨z, -, rfl⟩
      exact abs_nonneg _
    · rfl
  refine ⟨⟨?_⟩, ?_, ?_, ?_, sb, sb_pos, ?_⟩
  · rw [hs, Measure.smul_apply, hQu, smul_eq_mul, ENNReal.inv_mul_cancel hI0 hIt]
  · show (M strip).toReal = _
    rw [hI, ENNReal.toReal_ofReal hpi.le]
  · rw [hs, ← hI, Measure.prod_smul_right, smul_smul, ENNReal.mul_inv_cancel hI0 hIt, one_smul]
    exact campbell_prod h1 h2 h3 h4 h5
  · rw [hs]
    refine Measure.ae_smul_measure ?_ _
    have f1 : Measurable fun a : ChainShape => a.2.1 := by fun_prop
    have f2 : Measurable fun a : ChainShape => a.2.2 := by fun_prop
    have hms : MeasurableSet {a : ChainShape | 0 ≤ a.2.1 ∧ 0 < a.2.2} :=
      (measurableSet_le measurable_const f1).inter (measurableSet_lt measurable_const f2)
    rw [hQ, ae_map_iff measurable_snd.aemeasurable hms]
    exact ae_restrict_of_ae hae
  · rw [hs, lintegral_smul_measure, smul_eq_mul, hQ, lintegral_map (by fun_prop) measurable_snd]
    exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 hI0)) (span_moment h1 h2 h3 h4 h5).lt_top

#print axioms E4_chain_of
end CriticalFK.P618
