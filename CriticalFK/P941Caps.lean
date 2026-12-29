import CriticalFK.P941Point
import CriticalFK.P601
import CriticalFK.P602Area

/-! P941, part 9: the bound `cap a b (total area)` has a finite integral over the sphere, and over the scaled disks at most this integral. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P941
open S49 P616
open ST3 (LoopCollection)

theorem plane_sigma (ht : E1_twoEnded) : SigmaFinite twoEnded := by
  refine SigmaFinite.of_map _ ht.2.2.1 ?_
  rw [ht.2.2.2.2.1]
  exact SigmaFinite.withDensity_of_ne_top' fun v => ENNReal.ofReal_ne_top

theorem disk_sigma {l : ℝ} (hl : 0 < l) : SigmaFinite (discLaw 2 l) := by
  have h := P601.E1_marks_of l hl
  refine SigmaFinite.of_map _ h.2.2.1 ?_
  rw [h.2.2.2.1]
  refine SigmaFinite.withDensity_of_ne_top' fun v => ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
  unfold S04.areaDensity
  split_ifs
  · exact ENNReal.ofReal_ne_top
  · exact ENNReal.zero_ne_top

theorem ball_mass (ht : E1_twoEnded) {f : ℝ≥0∞ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f (mass 2 y.1) ∂ballLaw = ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal v⁻¹ * f (ENNReal.ofReal v) := by
  have := plane_sigma ht
  have hg : Measurable fun v : ℝ => f (ENNReal.ofReal v) := hf.comp ENNReal.measurable_ofReal
  have m1 : Measurable fun h : CField => f (mass 2 h) := hf.comp P602.measurable_mass
  have e : ∫⁻ y : Ball, f (mass 2 y.1) ∂ballLaw = ∫⁻ h, f (mass 2 h) ∂twoEnded := by
    have mm : Measurable fun y : CField × LoopCollection => f (mass 2 y.1) := m1.comp measurable_fst
    rw [ballLaw, lintegral_prod _ mm.aemeasurable]
    exact lintegral_congr fun h => (lintegral_const (f (mass 2 h))).trans (by rw [measure_univ, mul_one])
  have e2 : ∫⁻ h, f (mass 2 h) ∂twoEnded = ∫⁻ h : CField, f (ENNReal.ofReal (mass 2 h).toReal) ∂twoEnded :=
    lintegral_congr_ae (ht.2.2.2.1.mono fun h H => by simp only; rw [ENNReal.ofReal_toReal H.2.ne])
  have md : Measurable fun v : ℝ => ENNReal.ofReal v⁻¹ := measurable_inv.ennreal_ofReal
  rw [e, e2, ← lintegral_map' (f := fun v : ℝ => f (ENNReal.ofReal v)) hg.aemeasurable ht.2.2.1, ht.2.2.2.2.1, lintegral_withDensity_eq_lintegral_mul _ md hg]
  rfl

theorem density_le {l v : ℝ} (hl : 0 < l) (hv0 : 0 < v) :
    ENNReal.ofReal (l ^ (-2 : ℝ)) * (ENNReal.ofReal v * S04.areaDensity 1 l v) ≤ ENNReal.ofReal v⁻¹ := by
  rw [S04.areaDensity, if_pos hv0, ← ENNReal.ofReal_mul hv0.le, ← ENNReal.ofReal_mul (Real.rpow_nonneg hl.le _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : v ^ (-1 - (1 : ℝ)) = v⁻¹ * v⁻¹ := by rw [sub_eq_add_neg, Real.rpow_add hv0, Real.rpow_neg_one]
  have h2 : l ^ (-2 : ℝ) * l ^ (2 * (1 : ℝ)) = 1 := by rw [← Real.rpow_add hl]; norm_num
  have h3 : Real.exp (-(l ^ 2) / v) ≤ 1 := Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg l]) hv0.le)
  rw [h1, Real.Gamma_one, div_one]
  calc l ^ (-2 : ℝ) * (v * (l ^ (2 * (1 : ℝ)) * (v⁻¹ * v⁻¹) * Real.exp (-(l ^ 2) / v)))
      = (l ^ (-2 : ℝ) * l ^ (2 * (1 : ℝ))) * (v * v⁻¹) * v⁻¹ * Real.exp (-(l ^ 2) / v) := by ring
    _ = v⁻¹ * Real.exp (-(l ^ 2) / v) := by rw [h2, mul_inv_cancel₀ hv0.ne', one_mul, one_mul]
    _ ≤ v⁻¹ := mul_le_of_le_one_right (inv_nonneg.2 hv0.le) h3

/-- The area of the scaled disk has at most the density `1/v` of the sphere. -/
theorem scaled_le (ht : E1_twoEnded) {l : ℝ} (hl : 0 < l) {f : ℝ≥0∞ → ℝ≥0∞} (hf : Measurable f) :
    ENNReal.ofReal (l ^ (-2 : ℝ)) * ∫⁻ x, f (mass 2 x.1) ∂coreLaw l ≤ ∫⁻ y, f (mass 2 y.1) ∂ballLaw := by
  have h := P601.E1_marks_of l hl
  have := disk_sigma hl
  have hg : Measurable fun v : ℝ => f (ENNReal.ofReal v) := hf.comp ENNReal.measurable_ofReal
  have m1 : Measurable fun h : PField => f (mass 2 h) := hf.comp P601.measurable_mass
  have e : ∫⁻ x : Core, f (mass 2 x.1) ∂coreLaw l = ∫⁻ h, f (mass 2 h) ∂discLaw 2 l := by
    have mm : Measurable fun y : PField × LoopCollection => f (mass 2 y.1) := m1.comp measurable_fst
    rw [coreLaw, lintegral_prod _ mm.aemeasurable]
    exact lintegral_congr fun h => (lintegral_const (f (mass 2 h))).trans (by rw [measure_univ, mul_one])
  have e2 : ∫⁻ h, f (mass 2 h) ∂discLaw 2 l = ∫⁻ h : PField, f (ENNReal.ofReal (mass 2 h).toReal) ∂discLaw 2 l :=
    lintegral_congr_ae (h.2.1.mono fun h H => by simp only; rw [ENNReal.ofReal_toReal H.2.2.ne])
  have md : Measurable fun v : ℝ => ENNReal.ofReal v * S04.areaDensity 1 l v := by
    refine ENNReal.measurable_ofReal.mul ?_
    unfold S04.areaDensity
    exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const
  rw [e, e2, ← lintegral_map' (f := fun v : ℝ => f (ENNReal.ofReal v)) hg.aemeasurable h.2.2.1, h.2.2.2.1, lintegral_withDensity_eq_lintegral_mul _ md hg,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ball_mass ht hf, ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_mono fun v => ?_
  by_cases hv : 0 < v
  · rw [indicator_of_mem (show v ∈ Ioi (0 : ℝ) from hv), Pi.mul_apply, ← mul_assoc]
    exact mul_le_mul_left (density_le hl hv) _
  · rw [Pi.mul_apply, S04.areaDensity, if_neg hv]; simp

theorem cap_fin (ht : E1_twoEnded) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) : ∫⁻ y, cap a b (mass 2 y.1) ∂ballLaw < ⊤ := by
  rw [ball_mass ht (cap_meas a b)]
  have hi : IntegrableOn (fun v : ℝ => (1 + b) * v ^ (-2 : ℝ)) (Ioi (a / 2)) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) (half_pos ha)).const_mul _
  refine lt_of_le_of_lt ?_ (Integrable.lintegral_lt_top hi)
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_mono fun v => ?_
  by_cases hv : 0 < v
  swap
  · rw [indicator_of_notMem (show v ∉ Ioi (0 : ℝ) from hv)]; exact zero_le
  rw [indicator_of_mem (show v ∈ Ioi (0 : ℝ) from hv)]
  by_cases hva : a ≤ v
  swap
  · rw [cap, if_neg (by rwa [ENNReal.ofReal_le_ofReal_iff hv.le]), mul_zero]; exact zero_le
  rw [indicator_of_mem (show v ∈ Ioi (a / 2) from (half_lt_self ha).trans_le hva), cap, if_pos (ENNReal.ofReal_le_ofReal hva)]
  have h1 : ENNReal.ofReal ((1 + b)⁻¹ * v) ≤ 1 + (ENNReal.ofReal v - ENNReal.ofReal b) := by
    rw [← ENNReal.ofReal_sub _ hb, ← ENNReal.ofReal_one]
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (ENNReal.ofReal_add_le (p := 1) (q := max (v - b) 0) |>.trans ?_)
    · rw [inv_mul_le_iff₀ (by linarith)]
      have h2 := le_max_left (v - b) 0
      have h3 := le_max_right (v - b) 0
      nlinarith [mul_nonneg hb h3]
    · rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le]
  have hpos : 0 < (1 + b)⁻¹ * v := mul_pos (inv_pos.2 (by linarith)) hv
  calc _ ≤ ENNReal.ofReal v⁻¹ * (ENNReal.ofReal ((1 + b)⁻¹ * v))⁻¹ := mul_le_mul_right (ENNReal.inv_le_inv.2 h1) _
    _ = ENNReal.ofReal ((1 + b) * v ^ (-2 : ℝ)) := by
      rw [← ENNReal.ofReal_inv_of_pos hpos, ← ENNReal.ofReal_mul (inv_nonneg.2 hv.le)]
      congr 1
      rw [show (-2 : ℝ) = -1 + -1 by norm_num, Real.rpow_add hv, Real.rpow_neg_one, mul_inv, inv_inv]
      ring

theorem cap_tendsto {a b : ℝ} {s : ℕ → ℝ≥0∞} {t : ℝ≥0∞} (hs : Tendsto s atTop (𝓝 t)) (h : t ≠ ENNReal.ofReal a) :
    Tendsto (fun j => cap a b (s j)) atTop (𝓝 (cap a b t)) := by
  rcases h.lt_or_gt with h | h
  · rw [cap, if_neg h.not_ge]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hs.eventually_lt_const h] with j hj
    rw [cap, if_neg hj.not_ge]
  · rw [cap, if_pos h.le]
    refine (tendsto_inv_iff.2 (tendsto_const_nhds.add (ENNReal.Tendsto.sub hs tendsto_const_nhds (Or.inr ENNReal.ofReal_ne_top)))).congr' ?_
    filter_upwards [hs.eventually_const_lt h] with j hj
    rw [cap, if_pos hj.le]

end CriticalFK.P941
