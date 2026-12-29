import CriticalFK.P620Plan
import CriticalFK.P47Measurability
import CriticalFK.P47MassProperties

/-! P773: `P620.Gap2`. Small powers of the amplitude `L_t A^(-1/2)` tend to 1 in mean, uniformly in `t`, and the seam moment lies between the
radial moments up to this error. Instead of Cauchy-Schwarz: `|ab-1| ≤ |a-1| + |b-1| + (a-1)² + (b-1)²`, so only one-variable limits are needed. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P773
open P620

/-- Distance of `x^p` from 1, with its square. -/
def dev (p x : ℝ) : ℝ := |x ^ p - 1| + (x ^ p - 1) ^ 2

theorem dev_nonneg (p x : ℝ) : 0 ≤ dev p x := by unfold dev; positivity

theorem measurable_dev (p : ℝ) : Measurable (dev p) := by
  unfold dev
  have h : Measurable fun x : ℝ => x ^ p - 1 := (measurable_id.pow_const p).sub_const 1
  exact (continuous_abs.measurable.comp h).add (h.pow_const 2)

theorem rpow_le_one_add {x p r : ℝ} (hx : 0 < x) (hp : 0 ≤ p) (hpr : p ≤ r) : x ^ p ≤ 1 + x ^ r := by
  rcases le_total x 1 with h | h
  · exact (Real.rpow_le_one hx.le h hp).trans (le_add_of_nonneg_right (Real.rpow_nonneg hx.le r))
  · exact (Real.rpow_le_rpow_of_exponent_le h hpr).trans (le_add_of_nonneg_left zero_le_one)

theorem dev_le {x p r : ℝ} (hx : 0 < x) (hp : 0 ≤ p) (hpr : 2 * p ≤ r) : dev p x ≤ 4 + 2 * x ^ r := by
  have h1 := rpow_le_one_add hx hp (show p ≤ r by linarith)
  have h2 := rpow_le_one_add hx (show 0 ≤ 2 * p by linarith) hpr
  have h0 : 0 < x ^ p := Real.rpow_pos_of_pos hx p
  have hs : x ^ (2 * p) = x ^ p * x ^ p := by rw [two_mul, Real.rpow_add hx]
  have ha : |x ^ p - 1| ≤ x ^ p + 1 := abs_le.2 ⟨by linarith, by linarith⟩
  unfold dev
  nlinarith

theorem abs_mul_sub_one_le (a b : ℝ) : |a * b - 1| ≤ (|a - 1| + (a - 1) ^ 2) + (|b - 1| + (b - 1) ^ 2) := by
  have h : a * b - 1 = (a - 1) + (b - 1) + (a - 1) * (b - 1) := by ring
  have h1 : |(a - 1) * (b - 1)| ≤ (a - 1) ^ 2 + (b - 1) ^ 2 :=
    abs_le.2 ⟨by nlinarith [sq_nonneg ((a - 1) + (b - 1)), sq_nonneg (a - 1), sq_nonneg (b - 1)],
      by nlinarith [sq_nonneg ((a - 1) - (b - 1)), sq_nonneg (a - 1), sq_nonneg (b - 1)]⟩
  rw [h]
  have h2 := abs_add_le ((a - 1) + (b - 1)) ((a - 1) * (b - 1))
  have h3 := abs_add_le (a - 1) (b - 1)
  linarith

/-- One positive variable with one finite positive moment: its small powers tend to 1. -/
theorem dev_tendsto {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : AEMeasurable X μ) (hpos : ∀ᵐ x ∂μ, 0 < X x) {r : ℝ} (hr : 0 < r)
    (hm : ∫⁻ x, ENNReal.ofReal (X x ^ r) ∂μ < ⊤) :
    Tendsto (fun p => ∫⁻ x, ENNReal.ofReal (dev p (X x)) ∂μ) (𝓝[>] 0) (𝓝 0) := by
  have key := tendsto_lintegral_filter_of_dominated_convergence' (μ := μ) (l := 𝓝[>] (0 : ℝ))
    (F := fun p x => ENNReal.ofReal (dev p (X x))) (f := fun _ => 0)
    (fun x => 4 + 2 * ENNReal.ofReal (X x ^ r))
    (Eventually.of_forall fun p => ((measurable_dev p).comp_aemeasurable hX).ennreal_ofReal) ?_ ?_ ?_
  · simpa using key
  · have hsmall : ∀ᶠ p in 𝓝[>] (0 : ℝ), p < r / 2 :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (half_pos hr))
    filter_upwards [hsmall, eventually_mem_nhdsWithin] with p hp hp0
    filter_upwards [hpos] with x hx
    refine (ENNReal.ofReal_le_ofReal (dev_le hx (le_of_lt hp0) (by linarith : 2 * p ≤ r))).trans ?_
    rw [ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_mul (by norm_num)]
    simp
  · rw [lintegral_add_left measurable_const, lintegral_const_mul' _ _ (by simp), lintegral_const, measure_univ, mul_one]
    exact (ENNReal.add_lt_top.2 ⟨by simp, ENNReal.mul_lt_top (by simp) hm⟩).ne
  · filter_upwards [hpos] with x hx
    have hc : Tendsto (fun p : ℝ => X x ^ p) (𝓝[>] 0) (𝓝 1) := by
      simpa using ((Real.continuousAt_const_rpow (a := X x) (b := 0) hx.ne').tendsto).mono_left nhdsWithin_le_nhds
    have h1 : Tendsto (fun p : ℝ => X x ^ p - 1) (𝓝[>] 0) (𝓝 0) := by simpa using hc.sub_const 1
    have h2 : Tendsto (fun p : ℝ => dev p (X x)) (𝓝[>] 0) (𝓝 0) := by
      simpa [dev] using h1.abs.add (h1.pow 2)
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp h2

theorem measurable_area : Measurable (S08.totalCylinderArea 2) := by
  have h : S08.totalCylinderArea 2 = fun ω => (S01.criticalTotal ω).toReal := by
    funext ω; simp [S08.totalCylinderArea]
  rw [h]
  exact (P47.measurable_criticalTotal P47.measurable_lateralCritical).ennreal_toReal

theorem radialDeficit_nonneg (a : ℝ) (ω : S01.ShapeSample) (t : ℝ) : 0 ≤ S01.radialDeficit a ω t := by
  unfold S01.radialDeficit
  split_ifs <;> exact Real.sqrt_nonneg _

theorem radialExtreme_nonneg (upper : Bool) (t w : ℝ) (ω : S01.ShapeSample) : 0 ≤ S08.radialExtreme upper 2 t w ω := by
  have h : ∀ y ∈ S01.radialDeficit (S01.drift 2) ω '' Icc (t - w) (t + w), 0 ≤ y := by
    rintro _ ⟨s, -, rfl⟩; exact radialDeficit_nonneg _ _ _
  unfold S08.radialExtreme
  cases upper
  · simpa using Real.sInf_nonneg h
  · simpa using Real.sSup_nonneg h

/-- Powers of `c exp(-R)`. -/
theorem mul_exp_rpow {c : ℝ} (hc : 0 ≤ c) (R p : ℝ) : (c * Real.exp (-R)) ^ p = c ^ p * Real.exp (-p * R) := by
  rw [Real.mul_rpow hc (Real.exp_pos _).le, ← Real.exp_mul]
  congr 2; ring

theorem amplitude_measurable (hL : S49.E4_length) (t : ℝ) : AEMeasurable (amplitude t) (S08.palmShapeInput S49.whole) :=
  (hL.2.1 t).1.mul ((measurable_area.comp measurable_fst).pow_const _).aemeasurable

/-- The moving time drops out by stationarity. -/
theorem dev_stationary (hL : S49.E4_length) (p t : ℝ) :
    ∫⁻ x, ENNReal.ofReal (dev p (S49.lateralLen t x)) ∂S08.palmShapeInput S49.whole =
      ∫⁻ x, ENNReal.ofReal (dev p (S49.lateralLen 0 x)) ∂S08.palmShapeInput S49.whole := by
  have hF : Measurable fun y : ℝ × ℝ => ENNReal.ofReal (dev p y.1) := ((measurable_dev p).comp measurable_fst).ennreal_ofReal
  have hw : Measurable fun x : S01.ShapeSample × S08.ChainShape => x.2.2.1 := measurable_snd.snd.fst
  have hpair : ∀ s : ℝ, AEMeasurable (fun x => (S49.lateralLen s x, x.2.2.1)) (S08.palmShapeInput S49.whole) :=
    fun s => (hL.2.1 s).1.prodMk hw.aemeasurable
  have h := congrArg (fun ν => ∫⁻ y, ENNReal.ofReal (dev p y.1) ∂ν) (hL.2.2.2.1 t)
  simpa only [lintegral_map' hF.aemeasurable (hpair _)] using h

theorem powerError_tendsto (hL : S49.E4_length) (hC : S49.E4_chain) (T : ℝ) :
    Tendsto (fun p => powerError p T) (𝓝[>] 0) (𝓝 0) := by
  have : IsProbabilityMeasure (S08.chainShapeLaw S49.whole) := hC.1
  have : IsProbabilityMeasure (S08.palmShapeInput S49.whole) := by unfold S08.palmShapeInput; infer_instance
  obtain ⟨p₀, hp₀, C, hCtop, hmom⟩ := hL.2.2.1
  let Y : S01.ShapeSample × S08.ChainShape → ℝ := fun x => S08.totalCylinderArea 2 x.1 ^ (-(1 / 2 : ℝ))
  have mY : Measurable Y := (measurable_area.comp measurable_fst).pow_const _
  have hB := dev_tendsto (hL.2.1 0).1 ((hL.2.1 0).2.2.mono fun x h => h.1) hp₀ ((hmom 0).trans_lt hCtop)
  have hYm : ∫⁻ x, ENNReal.ofReal (Y x ^ (2 : ℝ)) ∂S08.palmShapeInput S49.whole < ⊤ := by
    have h1 : ∀ᵐ x ∂S08.palmShapeInput S49.whole,
        ENNReal.ofReal (Y x ^ (2 : ℝ)) = ENNReal.ofReal (S08.totalCylinderArea 2 x.1 ^ (-(1 : ℝ))) := by
      filter_upwards [(hL.2.1 0).2.2] with x hx
      change ENNReal.ofReal ((S08.totalCylinderArea 2 x.1 ^ (-(1 / 2 : ℝ))) ^ (2 : ℝ)) = _
      rw [← Real.rpow_mul hx.2.le]; norm_num
    rw [lintegral_congr_ae h1]
    have mg : Measurable fun ω => ENNReal.ofReal (S08.totalCylinderArea 2 ω ^ (-(1 : ℝ))) := (measurable_area.pow_const _).ennreal_ofReal
    unfold S08.palmShapeInput
    have h2 := lintegral_map (μ := S01.shapeLaw.prod (S08.chainShapeLaw S49.whole)) mg measurable_fst
    rw [← h2, Measure.map_fst_prod, measure_univ, one_smul]
    exact hL.1 1 one_pos
  have hY := dev_tendsto (μ := S08.palmShapeInput S49.whole) mY.aemeasurable
    ((hL.2.1 0).2.2.mono fun x h => Real.rpow_pos_of_pos h.2 _) two_pos hYm
  have hsum := hB.add hY
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => bot_le) fun p => ?_
  change powerError p T ≤ _ + _
  have mD : Measurable fun x => ENNReal.ofReal (dev p (Y x)) := ((measurable_dev p).comp mY).ennreal_ofReal
  rw [← dev_stationary hL p (T / p ^ 2), ← lintegral_add_right _ mD]
  refine lintegral_mono_ae ?_
  filter_upwards [(hL.2.1 (T / p ^ 2)).2.2] with x hx
  rw [← ENNReal.ofReal_add (dev_nonneg _ _) (dev_nonneg _ _)]
  refine ENNReal.ofReal_le_ofReal ?_
  change |(S49.lateralLen (T / p ^ 2) x * Y x) ^ p - 1| ≤ _
  rw [Real.mul_rpow hx.1.le (Real.rpow_pos_of_pos hx.2 _).le]
  exact abs_mul_sub_one_le _ _

theorem sandwich (hL : S49.E4_length) {p : ℝ} (hp : 0 < p) (T : ℝ) :
    radialMoment true p T ≤ S49.seamMoment p (T / p ^ 2) + powerError p T ∧
    S49.seamMoment p (T / p ^ 2) ≤ radialMoment false p T + powerError p T := by
  have mE : AEMeasurable (fun x => ENNReal.ofReal |amplitude (T / p ^ 2) x ^ p - 1|) (S08.palmShapeInput S49.whole) :=
    (continuous_abs.measurable.comp_aemeasurable (((amplitude_measurable hL _).pow_const p).sub_const 1)).ennreal_ofReal
  have hexp : ∀ (u : Bool) (x : S01.ShapeSample × S08.ChainShape),
      Real.exp (-p * S08.radialExtreme u 2 (T / p ^ 2) x.2.2.1 x.1) ≤ 1 := fun u x =>
    Real.exp_le_one_iff.2 (by nlinarith [mul_nonneg hp.le (radialExtreme_nonneg u (T / p ^ 2) x.2.2.1 x.1)])
  unfold radialMoment S49.seamMoment powerError
  rw [← lintegral_add_right' _ mE, ← lintegral_add_right' _ mE]
  constructor <;> refine lintegral_mono_ae ?_ <;>
    filter_upwards [(hL.2.1 (T / p ^ 2)).2.2, hL.2.2.2.2.2 (T / p ^ 2)] with x hx hs
  all_goals
    have hc : 0 < amplitude (T / p ^ 2) x := mul_pos hx.1 (Real.rpow_pos_of_pos hx.2 _)
    have hlo : amplitude (T / p ^ 2) x * Real.exp (-S08.radialExtreme true 2 (T / p ^ 2) x.2.2.1 x.1) ≤ S49.seamLen (T / p ^ 2) x := hs.1
    have hhi : S49.seamLen (T / p ^ 2) x ≤ amplitude (T / p ^ 2) x * Real.exp (-S08.radialExtreme false 2 (T / p ^ 2) x.2.2.1 x.1) := hs.2
    have hl0 : 0 ≤ S49.seamLen (T / p ^ 2) x := (mul_pos hc (Real.exp_pos _)).le.trans hlo
  · have h := Real.rpow_le_rpow (mul_pos hc (Real.exp_pos _)).le hlo hp.le
    rw [mul_exp_rpow hc.le] at h
    rw [← ENNReal.ofReal_add (Real.rpow_nonneg hl0 _) (abs_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := hexp true x
    have h2 := Real.exp_pos (-p * S08.radialExtreme true 2 (T / p ^ 2) x.2.2.1 x.1)
    nlinarith [neg_abs_le (amplitude (T / p ^ 2) x ^ p - 1), abs_nonneg (amplitude (T / p ^ 2) x ^ p - 1)]
  · have h := Real.rpow_le_rpow hl0 hhi hp.le
    rw [mul_exp_rpow hc.le] at h
    rw [← ENNReal.ofReal_add (Real.exp_pos _).le (abs_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := hexp false x
    have h2 := Real.exp_pos (-p * S08.radialExtreme false 2 (T / p ^ 2) x.2.2.1 x.1)
    nlinarith [le_abs_self (amplitude (T / p ^ 2) x ^ p - 1), abs_nonneg (amplitude (T / p ^ 2) x ^ p - 1)]

theorem Gap2_of : P620.Gap2 := fun hL hC =>
  ⟨fun T _ => powerError_tendsto hL hC T, fun _ hp T =>
    ⟨tsub_le_iff_right.2 (sandwich hL hp T).1, (sandwich hL hp T).2⟩⟩

end CriticalFK.P773
