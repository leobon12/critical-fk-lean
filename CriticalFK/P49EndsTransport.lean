import CriticalFK.P49SubcriticalLaw
import CriticalFK.P11AreaTransport
import CriticalFK.P11AreaShift
import CriticalFK.P11SphereRule
import CriticalFK.S33StatementsEnds

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P49
open ST2 S01

theorem endMarks_distinct {x : Sphere} (hx : x ≠ pt 0) (hi : x ≠ pole) :
    DistinctMarks (S33.endMarks x) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [S33.endMarks, pt, pole]

theorem continuous_endMarks : Continuous S33.endMarks := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp only [S33.endMarks, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two] <;> fun_prop

theorem end_normalizing_pt {x : ℂ} (hx : x ≠ 0) (z : ℂ) :
    normalizingMap (S33.endMarks (pt x)) (pt z) = pt (x * z) := by
  have hd : DistinctMarks (S33.endMarks (pt x)) :=
    endMarks_distinct (by simpa [pt] using hx) (by simp [pt, pole])
  rw [P48.normalizingMap_eq_fractional hd x 0 0 1 (by simpa using hx)
    (by intro i; fin_cases i <;> simp [S33.endMarks, fractional,
      standardMarks, pt, pole])]
  simp [fractional, pt, pole]

theorem conf_end_mul {x : ℂ} (hx : x ≠ 0) :
    MoT.Conf (fun z => x * z) ⊤ ⊤ :=
  ⟨(differentiable_const _ |>.mul differentiable_id).differentiableOn,
    (mul_right_injective₀ hx).injOn, fun _ _ => mem_univ _⟩

theorem end_hGamma {γ : ℝ} {h : PlaneField}
    (hr : ∃ H, localField (QGamma γ) H = h) {x : ℂ} (hx : x ≠ 0) :
    hGamma γ (h, S33.endMarks (pt x)) = MoT.chg γ ⊤ (fun z => x * z) h := by
  have hd : DistinctMarks (S33.endMarks (pt x)) :=
    endMarks_distinct (by simpa [pt] using hx) (by simp [pt, pole])
  have ht := recoordinate_spec (QGamma γ) (scalarize (QGamma γ) h)
    (normalizingMap (S33.endMarks (pt x))) (normalizingMap_spec hd).1
    ⊤ ⊤ (fun z => x * z) (conf_end_mul hx) (fun z _ => end_normalizing_pt hx z)
  rw [scalarize_spec _ _ hr, P11.restrict_top, P11.restrict_top] at ht
  exact P11.pullAdd_of_relation (conf_end_mul hx) ((conf_end_mul hx).corr_cont γ) ht

theorem end_area_transport {γ : ℝ} {h : PlaneField}
    (hr : ∃ H, localField (QGamma γ) H = h)
    (ha : MoT.Anc.AreaRule γ ⊤ h) {x : ℂ} (hx : x ≠ 0) :
    originalArea γ (hGamma γ (h, S33.endMarks (pt x))) =
      (originalArea γ h).map (normalizingMap (S33.endMarks (pt x))).symm := by
  have hc := conf_end_mul hx
  obtain ⟨hl, hn⟩ := P11.areaRule_chart_limit ha hc
  have hm : MoT.qArea γ (MoT.chg γ ⊤ (fun z => x * z) h) =
      (MoT.qArea γ h).map (fun z => x⁻¹ * z) := by
    ext B hB
    rw [ha.readings.chart ⊤ _ hc B (subset_univ _) hB,
      Measure.map_apply (by fun_prop) hB]
    congr 1
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      simpa [← mul_assoc, hx] using hw
    · intro hz
      exact ⟨x⁻¹ * z, hz, by simp [← mul_assoc, hx]⟩
  rw [end_hGamma hr hx]
  unfold originalArea
  rw [P11.planeArea_eq_of_limit hl (hn.1 0),
    P11.planeArea_eq_of_limit ha.readings.limit (ha.readings.diffuse.1 0), hm,
    Measure.map_map measurable_pt (by fun_prop),
    Measure.map_map (normalizingMap _).symm.continuous.measurable measurable_pt]
  congr 1
  funext z
  apply (normalizingMap (S33.endMarks (pt x))).injective
  simp only [Function.comp_apply, Homeomorph.apply_symm_apply]
  rw [end_normalizing_pt hx]
  simp [← mul_assoc, hx]

theorem ends_nuGamma_area {γ : ℝ} (hγ : Subcritical γ) (s : SubcriticalSample) :
    nuGamma γ s = originalArea γ (hGamma γ s) := by
  have hp : 0 < γ := lt_trans (Real.sqrt_pos.2 (by norm_num)) hγ.1
  have hc : 0 < 2 * (2 - γ) := by nlinarith [hγ.2]
  have he : Real.exp (γ * cGamma γ) = 2 * (2 - γ) := by
    unfold cGamma
    rw [← mul_assoc, mul_one_div_cancel hp.ne', one_mul, Real.exp_log hc]
  unfold nuGamma originalArea shiftedField
  rw [P11.planeArea_shift, Measure.map_smul, he, smul_smul,
    ENNReal.inv_mul_cancel (ne_of_gt (ENNReal.ofReal_pos.2 hc)) ENNReal.ofReal_ne_top,
    one_smul]
  exact measurable_pt.aemeasurable

theorem end_subcriticalState_normalize {γ : ℝ} (hγ : Subcritical γ)
    {h : PlaneField} (hr : ∃ H, localField (QGamma γ) H = h)
    (ha : MoT.Anc.AreaRule γ ⊤ h) (hp : originalArea γ h univ = 1)
    {x : Sphere} (hx : x ≠ pt 0) (hi : x ≠ pole) :
    subcriticalState γ (h, S33.endMarks x) =
      safeNormalize ((QGamma γ, rawShiftState γ h), S33.endMarks x) := by
  have hpos : 0 < γ := lt_trans (Real.sqrt_pos.2 (by norm_num)) hγ.1
  have hq : QGamma γ ≠ 0 := ne_of_gt (add_pos (div_pos (by norm_num) hpos)
    (div_pos hpos (by norm_num)))
  have hd := endMarks_distinct hx hi
  rw [safeNormalize_eq ⟨hq, hd⟩]
  apply Prod.ext
  · exact scalarize_shift_recoordinate (QGamma γ) hr (cGamma γ)
      (normalizingMap (S33.endMarks x)) (normalizingMap_spec hd).1
  · obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hi
    have hz : z ≠ 0 := by simpa [pt] using hx
    have he := (ends_nuGamma_area hγ (h, S33.endMarks (pt z))).trans
      (end_area_transport hr ha hz)
    change probabilityVersion (nuGamma γ (h, S33.endMarks (pt z))) =
      reembeddedArea (normalizingMap (S33.endMarks (pt z))) (rawShiftState γ h).2
    rw [he]
    unfold reembeddedArea rawShiftState
    rw [probabilityVersion_exact _ ⟨hp⟩]

end CriticalFK.P49
