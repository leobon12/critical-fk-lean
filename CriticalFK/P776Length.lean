import CriticalFK.P619Joint
import CriticalFK.P620Core
import CriticalFK.P602Area
import CriticalFK.P54SampleTransport

/-! P776: the length of a loop on the two-ended sphere: joint measurability, and its scaling in the height. The set `G` of shapes
is any Borel set whose charts are conformal. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P776
open S49 S08 S01
open P619 (gChart gEll ell)

variable {G : Set ChainShape}

abbrev Charts (G : Set ChainShape) : Prop := ∀ a ∈ G, ∀ t : ℝ, Conf (S49.seamChart t a) pWin deletedPlane

theorem gChart_conf (hG : Charts G) (y : ℝ × ChainShape) : Conf (gChart G y) pWin deletedPlane := by
  by_cases h : y.2 ∈ G
  · rw [P619.gChart_eq h]; exact hG _ h _
  · have : gChart G y = fun z => z := by funext z; exact ite_eq_right h
    rw [this]
    refine ⟨differentiableOn_id, injOn_id _, fun u hu => MoT.S08K.mem_del.2 ?_⟩
    rw [P625.points_ring] at hu
    exact norm_pos_iff.1 hu.1

theorem measurable_inside (mG : MeasurableSet G) (hG : Charts G) :
    Measurable fun p : CField × ℝ × ChainShape => chg 2 pWin (gChart G p.2) p.1 := by
  refine IGBlueprint.Lib.N29_2.measurable_pullAdd_chartFamily (gChart G) (fun y => corr 2 (gChart G y))
    (fun y => (gChart_conf hG y).diff) (fun y => (gChart_conf hG y).inj) (fun y => (gChart_conf hG y).maps)
    (fun z _ => P619.measurable_gChart mG z) (fun y => (gChart_conf hG y).corr_cont 2) fun z hz => ?_
  have hd : Measurable fun y => deriv (gChart G y) z := by
    set t : ℕ → ℂ := fun n => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) with ht
    have ht0 : Tendsto t atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have := (Complex.continuous_ofReal.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        simpa [ht, Function.comp_def] using this
      · have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        show t n ≠ 0
        simpa only [ht, ne_eq, Complex.ofReal_eq_zero] using this.ne'
    refine measurable_of_tendsto_metrizable (f := fun n y => (t n)⁻¹ • (gChart G y (z + t n) - gChart G y z))
      (fun n => ?_) (tendsto_pi_nhds.2 fun y => ?_)
    · simp only [smul_eq_mul]
      exact ((P619.measurable_gChart mG _).sub (P619.measurable_gChart mG _)).const_mul _
    · exact (((gChart_conf hG y).diff.differentiableAt (pWin.isOpen.mem_nhds hz)).hasDerivAt.tendsto_slope_zero).comp ht0
  exact measurable_const.mul (Real.measurable_log.comp hd.norm)

theorem measurable_gEll (mG : MeasurableSet G) (hG : Charts G) : Measurable (gEll G) :=
  P619.measurable_perim.comp (measurable_inside mG hG)

/-! ## Scaling -/

theorem perim_shift (k : PField) (s : ℝ) : perim 2 (shift k s) = ENNReal.ofReal (Real.exp s) * perim 2 k :=
  le_antisymm (P619.perim_le (u := fun _ => s) continuousOn_const fun _ _ => le_rfl)
    (P619.le_perim (u := fun _ => s) continuousOn_const fun _ _ => le_rfl)

theorem ell_shift {t : ℝ} {a : ChainShape} (h : Conf (S49.seamChart t a) pWin deletedPlane) (k : CField) (s : ℝ) :
    ell t a (shift k s) = ENNReal.ofReal (Real.exp s) * ell t a k := by
  have h2 : chg 2 pWin (S49.seamChart t a) (shift k s) = shift (chg 2 pWin (S49.seamChart t a) k) s :=
    S03S2.chg_add 2 h k (u := fun _ => s) continuousOn_const
  rw [ell, h2, perim_shift]; rfl

/-- The field of area one is the two-ended field at one height. -/
def unitHeight (ω : ShapeSample) : ℝ := -Real.log (criticalTotal ω).toReal / 2

/-- **The normalized perimeter does not depend on the height.** -/
theorem ratio_eq {t : ℝ} {a : ChainShape} (h : Conf (S49.seamChart t a) pWin deletedPlane) {ω : ShapeSample}
    (hm : mass 2 (chargedCylinder 2 (cylinderShape 0 ω)) = criticalTotal ω) (hp : positiveFinite (criticalTotal ω)) (m : ℝ) :
    (perim 2 (chg 2 pWin (S49.seamChart t a) (twoEndedAt (m, ω)))).toReal / Real.sqrt (mass 2 (twoEndedAt (m, ω))).toReal =
      S49.seamLen t (ω, a) := by
  have hA : 0 < (criticalTotal ω).toReal := ENNReal.toReal_pos hp.1.ne' hp.2.ne
  have h1 : twoEndedAt (m, ω) = shift (twoEndedAt (unitHeight ω, ω)) (m - unitHeight ω) := by
    rw [P602.shift_twoEndedAt]; simp
  have h2 : perim 2 (chg 2 pWin (S49.seamChart t a) (twoEndedAt (m, ω))) =
      ENNReal.ofReal (Real.exp (m - unitHeight ω)) * ell t a (twoEndedAt (unitHeight ω, ω)) := by
    rw [h1]; exact ell_shift h _ _
  have h3 : Real.sqrt (mass 2 (twoEndedAt (m, ω))).toReal = Real.exp (m - unitHeight ω) := by
    rw [P602.mass_twoEndedAt, hm, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]
    have h4 : Real.exp (2 * m) * (criticalTotal ω).toReal = Real.exp (m - unitHeight ω) ^ 2 := by
      nth_rw 1 [← Real.exp_log hA]
      rw [← Real.exp_add, ← Real.exp_nat_mul]
      congr 1; unfold unitHeight; push_cast; ring
    rw [h4, Real.sqrt_sq (Real.exp_pos _).le]
  rw [h2, h3, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, mul_div_cancel_left₀ _ (Real.exp_pos _).ne']
  rfl

/-! ## The window of the area -/

theorem window_volume {A : ℝ} (hA : 0 < A) :
    ((2 : ℝ≥0∞) • (volume : Measure ℝ)) {m | Real.exp (2 * m) * A ∈ Icc 1 (Real.exp 1)} = 1 := by
  have h : {m : ℝ | Real.exp (2 * m) * A ∈ Icc 1 (Real.exp 1)} = Icc (-Real.log A / 2) ((1 - Real.log A) / 2) := by
    ext m
    have e : Real.exp (2 * m) * A = Real.exp (2 * m + Real.log A) := by rw [Real.exp_add, Real.exp_log hA]
    rw [mem_ofPred_eq, e, mem_Icc, mem_Icc, Real.one_le_exp_iff, Real.exp_le_exp]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [h, Measure.smul_apply, Real.volume_Icc, smul_eq_mul, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_one]
  congr 1; ring

/-- Integration over the height with the area in the window `[1,e]`. -/
theorem height_integral {K : ShapeSample → ℝ≥0∞} (hK : Measurable K) :
    ∫⁻ z in {z | (mass 2 (twoEndedAt z)).toReal ∈ Icc 1 (Real.exp 1)}, K z.2 ∂heightLaw = ∫⁻ ω, K ω ∂shapeLaw := by
  have mW : MeasurableSet {z : ℝ × ShapeSample | (mass 2 (twoEndedAt z)).toReal ∈ Icc 1 (Real.exp 1)} :=
    (P602.measurable_massReal.comp P602.measurable_twoEndedAt) measurableSet_Icc
  have mI := (hK.comp measurable_snd).indicator mW (β := ℝ≥0∞)
  rw [← lintegral_indicator mW, heightLaw]
  refine (lintegral_prod_symm _ mI.aemeasurable).trans ?_
  refine lintegral_congr_ae ?_
  filter_upwards [P602.baseMass_eq, P602.total_positiveFinite] with ω hm hp
  have hA : 0 < (criticalTotal ω).toReal := ENNReal.toReal_pos hp.1.ne' hp.2.ne
  have e : ∀ m : ℝ, {z : ℝ × ShapeSample | (mass 2 (twoEndedAt z)).toReal ∈ Icc 1 (Real.exp 1)}.indicator (K ∘ Prod.snd) (m, ω) =
      {m : ℝ | Real.exp (2 * m) * (criticalTotal ω).toReal ∈ Icc 1 (Real.exp 1)}.indicator (fun _ => K ω) m := fun m => by
    have : (mass 2 (twoEndedAt (m, ω))).toReal = Real.exp (2 * m) * (criticalTotal ω).toReal := by
      rw [P602.mass_twoEndedAt, hm, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]
    simp only [indicator, mem_ofPred_eq, this, Function.comp_apply]
  refine (lintegral_congr e).trans ?_
  have mS : MeasurableSet {m : ℝ | Real.exp (2 * m) * (criticalTotal ω).toReal ∈ Icc 1 (Real.exp 1)} :=
    (show Measurable fun m : ℝ => Real.exp (2 * m) * (criticalTotal ω).toReal by fun_prop) measurableSet_Icc
  rw [lintegral_indicator_const mS, window_volume hA, mul_one]

end CriticalFK.P776
