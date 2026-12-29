import CriticalFK.P96Transfer
import CriticalFK.P96Tilt
import CriticalFK.P96Init

/-! P96. **U4.2-oscillation** (p. 36), with null measurability. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P96
open CriticalFK.S04 CriticalFK.P05

lemma hW : LQGMetric.IsWholePlaneGFF (id : PlaneField → PlaneField) S01.wholePlaneLaw :=
  P40.wholePlaneLaw_normalized.1

lemma sqrt2_sq : (√2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)

/-- A large oscillation forces a large block supremum. -/
lemma osc_block {H : ℝ → ℂ → PlaneField → ℝ} (hH : Version H) {A : ℝ} (hA : 0 < A) (n : ℕ)
    {x : ℝ} (hx : x ∈ enlargedInterval) {u : ℝ} {h : PlaneField}
    (hh : ∀ t x, semicircleAverage (T4 h) t x = semi H t x h)
    (hu : u < oscillation A n x (T4 h)) :
    u / 4 ≤ blockSup H (Real.exp (-(n : ℝ))) (x : ℂ) ⟨A, hA.le⟩ h := by
  have hr := Real.exp_pos (-(n : ℝ))
  have hc : Continuous fun z : ℝ => semicircleAverage (T4 h) n z := by
    simp only [hh]
    exact (continuous_semi hH h).comp (by fun_prop : Continuous fun z : ℝ => ((n : ℝ), z))
  obtain ⟨z, hz, huz⟩ := (lt_osc_iff hA n hx hc u).1 hu
  rw [hh, hh] at huz
  set r := Real.exp (-(n : ℝ))
  set S := blockSup H r (x : ℂ) ⟨A, hA.le⟩ h
  have hz1 : ‖(z : ℂ) - (x : ℂ)‖ ≤ r * ((⟨A, hA.le⟩ : ℝ≥0) : ℝ) := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
    change -(r * A) ≤ z - x ∧ z - x ≤ r * A
    have := hz.2
    constructor <;> nlinarith [this.1, this.2]
  have a1 : |H r z h - H (4 * r) x h| ≤ S :=
    block_dom hH.ver hr ⟨by linarith, le_rfl⟩ hz1 h
  have a2 : |H r x h - H (4 * r) x h| ≤ S :=
    block_dom hH.ver hr ⟨by linarith, le_rfl⟩ (by rw [sub_self, norm_zero]; positivity) h
  have e : semi H n z h - semi H n x h =
      √2 * ((H r z h - H (4 * r) x h) - (H r x h - H (4 * r) x h)) := by
    simp only [semi, r]; ring
  rw [e, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)] at huz
  have a3 := (abs_sub (H r z h - H (4 * r) x h) (H r x h - H (4 * r) x h)).trans (add_le_add a1 a2)
  have hs2 : (√2 : ℝ) ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hS : 0 ≤ S := (abs_nonneg _).trans a1
  have a4 : √2 * |(H r z h - H (4 * r) x h) - (H r x h - H (4 * r) x h)| ≤ 2 * (S + S) :=
    mul_le_mul hs2 a3 (abs_nonneg _) (by norm_num)
  linarith

lemma variance_semi {H : ℝ → ℂ → PlaneField → ℝ} (hH : Version H) (t x : ℝ) :
    averageVariance t x =
      2 * Var[fun h => H (Real.exp (-t)) (x : ℂ) h - H 4 0 h; S01.wholePlaneLaw] := by
  have hr := Real.exp_pos (-t)
  have h4 : (0 : ℝ) < 4 := by norm_num
  rw [averageVariance_eq hH, variance_of_integral_eq_zero (inc_law hW hH.ver hr h4 _ _).1
    (hH.ver.integral_sub hW hr h4 _ _), ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun h => ?_)
  simp only [semi, mul_pow, sq2]

theorem U4_2_oscillation_repaired_of : U4_2_oscillation_repaired := by
  refine ⟨pinned_continuous, fun A hA => ?_⟩
  obtain ⟨H, hH⟩ := exists_version
  let R : ℝ≥0 := ⟨A, hA.le⟩
  obtain ⟨C, c, hC, hc, hT⟩ := blockSup_gauss hW hH.ver R
  obtain ⟨D, hD, hTl⟩ := tilted_block hW hH.ver R
  -- the constants
  refine ⟨max 4 (max C (C ^ (1 / 2 : ℝ) * D)), c / 32, 1, by positivity, by positivity, one_pos,
    fun n x hx u hu => ?_, fun n x hx s t hs ht hxs hxt => ?_⟩
  · obtain ⟨s, hs, hsc, he⟩ := osc_ae hA n hx u
    set S := {h | u < oscillation A n x h}
    set S' := ⋃ z ∈ s, {h : PlaneField |
      u < |semicircleAverage h n z - semicircleAverage h n x|}
    have hS' : MeasurableSet S' := measurable_oscS n x u hsc
    set r := Real.exp (-(n : ℝ))
    have hr : 0 < r := Real.exp_pos _
    have hr1 : r ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (Nat.cast_nonneg n))
    set E := {h | u / 4 ≤ blockSup H r (x : ℂ) R h}
    have hE : MeasurableSet E :=
      measurableSet_le measurable_const (blockSup_measurable hH.ver hH.meas hr _ R)
    have hae : ∀ᵐ h ∂S01.wholePlaneLaw, h ∈ T4 ⁻¹' S' → h ∈ E := by
      have h1 : ∀ᵐ h ∂S01.wholePlaneLaw.map T4, (h ∈ S) = (h ∈ S') := by
        rw [← pinnedLaw_eq]; exact he
      filter_upwards [ae_of_ae_map measurable_T4.aemeasurable h1, ae_semi hH] with h a b h2
      exact osc_block hH hA n hx b (a.mpr h2)
    have hx1 : ‖(x : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_le.2 hx
    have hPE := hT r hr (x : ℂ) (u / 4) (by positivity)
    have hexp : Real.exp (-c * (u / 4) ^ 2) ≤ Real.exp (-(c / 32) * u ^ 2) := by
      apply Real.exp_le_exp.2
      nlinarith [mul_nonneg hc.le (sq_nonneg u)]
    refine ⟨hS'.nullMeasurableSet.congr he.symm, ?_, ?_⟩
    · calc pinnedLaw S = pinnedLaw S' := measure_congr he
        _ = S01.wholePlaneLaw (T4 ⁻¹' S') := by
            rw [pinnedLaw_eq, Measure.map_apply measurable_T4 hS']
        _ ≤ S01.wholePlaneLaw E := measure_mono_ae hae
        _ ≤ _ := hPE
        _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul
            ((le_max_left _ _).trans (le_max_right _ _)) hexp (Real.exp_pos _).le (by positivity))
    · have hac : gaussianTilt 1 n x ≪ pinnedLaw := withDensity_absolutelyContinuous _ _
      set V := Var[fun h => H r (x : ℂ) h - H 4 0 h; S01.wholePlaneLaw]
      set f : PlaneField → ℝ≥0∞ := fun h => ENNReal.ofReal
        (Real.exp (1 * semicircleAverage h n x - 1 ^ 2 * averageVariance n x / 2))
      have hf : Measurable f := by
        have := measurable_semicircle n x
        dsimp [f]; fun_prop
      have hfe : ∀ᵐ h ∂S01.wholePlaneLaw, f (T4 h) = ew (fun h => H r (x : ℂ) h - H 4 0 h) V h := by
        filter_upwards [ae_semi hH] with h b
        simp only [f, ew, b, variance_semi hH]
        congr 2
        simp only [semi]
        change 1 * (√2 * (H r x h - H 4 0 h)) - 1 ^ 2 * (2 * V) / 2 = _
        ring
      calc gaussianTilt 1 n x S = gaussianTilt 1 n x S' := measure_congr (hac.ae_eq he)
        _ = ∫⁻ h in S', f h ∂pinnedLaw := withDensity_apply _ hS'
        _ = ∫⁻ h in T4 ⁻¹' S', f (T4 h) ∂S01.wholePlaneLaw := by
            rw [pinnedLaw_eq, setLIntegral_map hS' hf measurable_T4]
        _ ≤ ∫⁻ h in E, f (T4 h) ∂S01.wholePlaneLaw :=
            lintegral_mono' (Measure.restrict_mono_ae hae) le_rfl
        _ = ∫⁻ h in E, ew (fun h => H r (x : ℂ) h - H 4 0 h) V h ∂S01.wholePlaneLaw :=
            lintegral_congr_ae (ae_restrict_of_ae hfe)
        _ ≤ S01.wholePlaneLaw E ^ (1 / 2 : ℝ) * ENNReal.ofReal D :=
            hTl r hr hr1 (x : ℂ) hx1 (u / 4) hE
        _ ≤ ENNReal.ofReal (C * Real.exp (-c * (u / 4) ^ 2)) ^ (1 / 2 : ℝ) * ENNReal.ofReal D := by
            gcongr
        _ = ENNReal.ofReal (C ^ (1 / 2 : ℝ) * D * Real.exp (-(c / 32) * u ^ 2)) := by
            rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
              ← ENNReal.ofReal_mul (by positivity),
              Real.mul_rpow hC.le (Real.exp_pos _).le, ← Real.exp_mul]
            congr 1
            rw [show -c * (u / 4) ^ 2 * (1 / 2) = -(c / 32) * u ^ 2 by ring]
            ring
        _ ≤ _ := by
            apply ENNReal.ofReal_le_ofReal
            gcongr
            exact (le_max_right _ _).trans (le_max_right _ _)
  · rw [integral_pinned hH, Real.rpow_one]
    set r := Real.exp (-(n : ℝ))
    have hr : 0 < r := Real.exp_pos _
    have e : ∀ h, (semi H n (x + r * s) h - semi H n (x + r * t) h) ^ 2 =
        2 * (H r ((x + r * s : ℝ) : ℂ) h - H r ((x + r * t : ℝ) : ℂ) h) ^ 2 := fun h => by
      have : semi H n (x + r * s) h - semi H n (x + r * t) h =
          √2 * (H r ((x + r * s : ℝ) : ℂ) h - H r ((x + r * t : ℝ) : ℂ) h) := by
        simp only [semi, r]; ring
      rw [this, mul_pow, sq2]
    simp only [e]
    rw [integral_const_mul]
    have h1 := hH.ver.integral_sq_sub hW hr hr ((x + r * s : ℝ) : ℂ) ((x + r * t : ℝ) : ℂ)
    have h2 : ‖((x + r * s : ℝ) : ℂ) - ((x + r * t : ℝ) : ℂ)‖ = r * |s - t| := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        show x + r * s - (x + r * t) = r * (s - t) by ring, abs_mul, abs_of_pos hr]
    rw [h2, sub_self, abs_zero, zero_add, min_self, mul_div_cancel_left₀ _ hr.ne'] at h1
    calc _ ≤ 2 * (2 * |s - t|) := by gcongr
      _ = 4 * |s - t| := by ring
      _ ≤ _ := by gcongr; exact le_max_left _ _

end CriticalFK.P96
