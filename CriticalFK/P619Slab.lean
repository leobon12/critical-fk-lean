import CriticalFK.P619Decay
import CriticalFK.P619Cyl
import CriticalFK.P619Len
import CriticalFK.P710Pathwise

/-! P619: the relative area of a slab around the loop decays in the height, integrably. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P619
open S49 S08 S01

theorem slabI_log {K : ℕ} {t : ℝ} {a : ChainShape} {z : ℂ} (hz : z ∈ slabI K t a) :
    Real.log ‖z‖ ∈ Icc (t - wide (K + 1) a) (t + wide (K + 1) a) := by
  obtain ⟨-, h1, h2⟩ := hz
  have e : (wide (K + 1) a : ℝ) = wide K a + 1 := by unfold wide; push_cast; ring
  rw [e]
  exact ⟨by linarith [Int.lt_floor_add_one t], by linarith [Int.floor_le t]⟩

theorem cyl_slab {s : ℝ} (hs : 0 < s) (K : ℕ) (t : ℝ) {x : Smp} (hω : Starts x.1) :
    criticalCylinderMeasure x.1 (slabI K t x.2) ^ s ≤ dip (2 * s) t (K + 1) x * lateralCritical x.1 (slabI K t x.2) ^ s := by
  set D := dip (2 * s) t (K + 1) x
  have h1 : criticalCylinderMeasure x.1 (slabI K t x.2) ≤ D ^ (1 / s) * lateralCritical x.1 (slabI K t x.2) := by
    rw [criticalCylinderMeasure, withDensity_apply _ (meas_slabI _ _ _), ← setLIntegral_const]
    refine setLIntegral_mono' (meas_slabI _ _ _) fun z hz => ?_
    have h2 := ENNReal.rpow_le_rpow (dip_spec (κ := 2 * s) (by positivity) t (K + 1) hω (slabI_log hz)) (show 0 ≤ 1 / s by positivity)
    rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul] at h2
    refine le_trans (le_of_eq ?_) h2
    congr 2; field_simp
  refine (ENNReal.rpow_le_rpow h1 hs.le).trans (le_of_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ hs.le, ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hs.ne', ENNReal.rpow_one]

theorem area_at {ω : ShapeSample} (hω : Starts ω) (m : ℝ) (S : Set ℂ) :
    S41.area 2 (twoEndedAt (m, ω)) S = ENNReal.ofReal (Real.exp (2 * m)) * criticalCylinderMeasure ω S := by
  have ha : S41.area 2 (chargedCylinder 2 (cylinderShape 0 ω)) = criticalCylinderMeasure ω := by
    rw [area_crit]; exact P51.criticalCylinderMeasure_eq (P44.radial_continuous hω 0).1
  rw [P710.area_twoEndedAt ha m]; rfl

/-- The variable next to the decay. -/
def zed (B : Set ℂ) (K : ℕ) (s t : ℝ) (x : Smp) : ℝ≥0∞ := lateralCritical x.1 (slabI K t x.2) ^ s * criticalCylinderMeasure x.1 B ^ (-s)

/-- The lateral area of a slab around `t`. -/
def latN (t : ℝ) (ω : ShapeSample) (n : ℕ) : ℝ≥0∞ := lateralCritical ω (cylinderSlab ((⌊t⌋ : ℝ) - (n : ℝ)) ((⌊t⌋ : ℝ) + (n : ℝ)))

theorem measurable_latN (t : ℝ) : Measurable fun p : ShapeSample × ℕ => latN t p.1 p.2 :=
  measurable_from_prod_countable_left fun n => measurable_latS (S := cylinderSlab ((⌊t⌋ : ℝ) - (n : ℝ)) ((⌊t⌋ : ℝ) + (n : ℝ))) (P44.measurableSet_slab _ _)

section
attribute [local irreducible] latN
theorem measurable_latN' (K : ℕ) (t : ℝ) : Measurable fun x : Smp => latN t x.1 (wide K x.2) := by
  have h2 : Measurable fun x : Smp => (x.1, wide K x.2) := measurable_fst.prodMk ((measurable_wide K).comp measurable_snd)
  exact (measurable_latN t).comp h2
end

theorem measurable_latslab (K : ℕ) (t : ℝ) : Measurable fun x : Smp => lateralCritical x.1 (slabI K t x.2) := measurable_latN' K t

theorem measurable_zed {B : Set ℂ} (hB : MeasurableSet B) (K : ℕ) (s t : ℝ) : Measurable (zed B K s t) :=
  ((measurable_latslab K t).pow_const s).mul (((measurable_cylS hB).comp measurable_fst).pow_const _)

/-- The ratio of two areas does not see the height of the field. -/
theorem ratio_le {s : ℝ} (hs : 0 < s) (K : ℕ) (t m : ℝ) (B : Set ℂ) {x : Smp} (hω : Starts x.1) :
    (S41.area 2 (twoEndedAt (m, x.1)) (slabI K t x.2) / S41.area 2 (twoEndedAt (m, x.1)) B) ^ s ≤ dip (2 * s) t (K + 1) x * zed B K s t x := by
  have h0 : ENNReal.ofReal (Real.exp (2 * m)) ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  rw [area_at hω, area_at hω, ENNReal.mul_div_mul_left _ _ h0 ENNReal.ofReal_ne_top, ENNReal.div_rpow_of_nonneg _ _ hs.le, div_eq_mul_inv, ← ENNReal.rpow_neg, zed,
    ← mul_assoc]
  exact mul_le_mul_left (cyl_slab hs K t hω) _

theorem rpow_le_one_add (x : ℝ≥0∞) {q a : ℝ} (hq : 0 ≤ q) (h : q ≤ a) : x ^ q ≤ 1 + x ^ a := by
  rcases le_total x 1 with hx | hx
  · exact (ENNReal.rpow_le_one hx hq).trans le_self_add
  · exact (ENNReal.rpow_le_rpow_of_exponent_le hx h).trans le_add_self

theorem latslab_moment (hC : E4_chain) : ∃ s₀ > (0 : ℝ), ∀ K : ℕ, 1 ≤ K → ∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ t : ℝ,
    ∫⁻ x : Smp, lateralCritical x.1 (slabI K t x.2) ^ s₀ ∂plaw ≤ M := by
  have := hC.1
  obtain ⟨-, -, -, hpos, b, hb, hfin⟩ := hC
  obtain ⟨s, hs, -, C, hCt, h⟩ := wide_moment
  refine ⟨s, hs, fun K hK => ⟨ENNReal.ofReal (2 * (1 / b + 1 + K)) * C * ∫⁻ a, ENNReal.ofReal (Real.exp (b * a.2.1)) ∂chainShapeLaw whole,
    ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hCt) hfin, fun t => ?_⟩⟩
  rw [plaw, palmShapeInput, lintegral_prod_symm _ ((measurable_latslab K t).pow_const s).aemeasurable, ← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_mono_ae ?_
  filter_upwards [hpos] with a ha
  have hw1 : 1 ≤ 2 * wide K a := by unfold wide; omega
  refine (h (⌊t⌋ - wide K a) (⌊t⌋ + wide K a) (2 * wide K a) hw1 (by push_cast; linarith)).trans ?_
  have h4 : (wide K a : ℝ) ≤ a.2.1 + 1 + K := by
    unfold wide; push_cast; linarith [(Nat.ceil_lt_add_one ha.1).le]
  have h5 : 1 + b * a.2.1 ≤ Real.exp (b * a.2.1) := by linarith [Real.add_one_le_exp (b * a.2.1)]
  have h6 : 1 ≤ Real.exp (b * a.2.1) := Real.one_le_exp (mul_nonneg hb.le ha.1)
  have h7 : ((2 * wide K a : ℕ) : ℝ) ≤ 2 * (1 / b + 1 + K) * Real.exp (b * a.2.1) := by
    have h8 : a.2.1 ≤ 1 / b * Real.exp (b * a.2.1) := by
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hb]; linarith
    have hK0 : (0 : ℝ) ≤ K := K.cast_nonneg
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h6 (show 0 ≤ 1 + (K : ℝ) by linarith)]
  calc ((2 * wide K a : ℕ) : ℝ≥0∞) * C = ENNReal.ofReal ((2 * wide K a : ℕ) : ℝ) * C := by rw [ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (2 * (1 / b + 1 + K) * Real.exp (b * a.2.1)) * C := by gcongr
    _ = _ := by rw [ENNReal.ofReal_mul (by positivity)]; ring

theorem zed_moment (hC : E4_chain) {B : Set ℂ} (hB : MeasurableSet B) (hn : ∀ q : ℝ, 0 < q → ∫⁻ ω, criticalCylinderMeasure ω B ^ (-q) ∂shapeLaw < ⊤) :
    ∃ s₁ > (0 : ℝ), ∀ K : ℕ, 1 ≤ K → ∀ s : ℝ, 0 < s → s ≤ s₁ → ∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ t : ℝ, ∫⁻ x, zed B K s t x ^ (10 : ℝ) ∂plaw ≤ M := by
  have := hC.1
  obtain ⟨s₀, h0, H⟩ := latslab_moment hC
  refine ⟨s₀ / 20, by positivity, fun K hK s hs hs1 => ?_⟩
  obtain ⟨M, hM, h⟩ := H K hK
  refine ⟨(1 + M) + ∫⁻ ω, criticalCylinderMeasure ω B ^ (-(20 * s)) ∂shapeLaw,
    ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, hM⟩, hn _ (by positivity)⟩, fun t => ?_⟩
  have m1 := (measurable_latslab K t).pow_const s₀
  have m2 : Measurable fun ω => criticalCylinderMeasure ω B ^ (-(20 * s)) := (measurable_cylS hB).pow_const _
  calc ∫⁻ x, zed B K s t x ^ (10 : ℝ) ∂plaw
      ≤ ∫⁻ x : Smp, (1 + lateralCritical x.1 (slabI K t x.2) ^ s₀) + criticalCylinderMeasure x.1 B ^ (-(20 * s)) ∂plaw := by
        refine lintegral_mono fun x => ?_
        refine (mul_rpow_split _ _ (by norm_num)).trans ?_
        rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
        refine add_le_add (rpow_le_one_add _ (by positivity) (by linarith)) (le_of_eq ?_)
        congr 1; ring
    _ = (1 + ∫⁻ x : Smp, lateralCritical x.1 (slabI K t x.2) ^ s₀ ∂plaw) + ∫⁻ ω, criticalCylinderMeasure ω B ^ (-(20 * s)) ∂shapeLaw := by
        rw [lintegral_add_left (m1.const_add 1), lintegral_add_left measurable_const, lintegral_const, one_mul]
        congr 1
        · congr 1
          have : IsProbabilityMeasure plaw := by unfold plaw palmShapeInput; infer_instance
          exact measure_univ
        · exact (measurePreserving_fst (μ := shapeLaw) (ν := chainShapeLaw whole)).lintegral_comp m2
    _ ≤ _ := by gcongr; exact h t

/-- The decay is integrable in the height. -/
theorem decay_line {κ : ℝ} (hκ : 0 < κ) : ∫⁻ t : ℝ, ENNReal.ofReal (216 * (1 + κ ^ 2 * |t|) ^ (-(6 / 5) : ℝ)) < ⊤ := by
  have h1 : Integrable fun x : ℝ => (1 + ‖x‖) ^ (-(6 / 5) : ℝ) := integrable_one_add_norm (by simp; norm_num)
  have h2 := (h1.comp_mul_left' (show κ ^ 2 ≠ 0 by positivity)).const_mul 216
  refine lt_of_le_of_lt (lintegral_mono fun t => le_of_eq ?_) h2.lintegral_lt_top
  simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (show 0 < κ ^ 2 by positivity)]

end CriticalFK.P619
