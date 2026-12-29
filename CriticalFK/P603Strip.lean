import CriticalFK.P601Chart
import CriticalFK.P603Shift

/-! P603, the marked disk of fixed perimeter and the bead measure, both on the sample space of the maximum-zero field. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Real
namespace CriticalFK.P603
open MoT MoT.Anc MoT.S03F1 MoT.S03A5 CriticalFK.S49 CriticalFK.S04

attribute [local irreducible] chg

variable {γ : ℝ}

/-! ## The chart of the mark -/

theorem star_unc (z : ℂ) : star (uncayley z) = -Complex.I * (1 + star z) / (1 - star z) := by
  simp [uncayley]

theorem chart_id {z u : ℂ} (hz : ‖z‖ < 1) (hu : ‖u‖ < 1) : uncayley (rootMap z u) = rootH (uncayley z) u := by
  have ne : ∀ y : ℂ, ‖y‖ < 1 → 1 - y ≠ 0 ∧ 1 + y ≠ 0 := fun y hy => by
    constructor
    · intro h; rw [← sub_eq_zero.1 h, norm_one] at hy; exact lt_irrefl _ hy
    · intro h; rw [show y = -1 by linear_combination h, norm_neg, norm_one] at hy; exact lt_irrefl _ hy
  have hz' : ‖star z‖ < 1 := by rwa [norm_star]
  obtain ⟨h1, h2⟩ := ne z hz
  obtain ⟨h3, h4⟩ := ne _ hz'
  have hw : 0 < (uncayley z).im := P88.conf_uncayley.maps (P88.mem_disk.2 hz)
  have hd := den_ne hw hu
  have ed : den (uncayley z) u = -Complex.I * ((1 - z) * (1 + star z) + u * (1 + z) * (1 - star z)) / ((1 - z) * (1 - star z)) := by
    unfold den; rw [star_unc]; unfold uncayley; field_simp; ring
  have hK : (1 - z) * (1 + star z) + u * (1 + z) * (1 - star z) ≠ 0 := fun h => hd (by rw [ed, h]; simp)
  have hN : 1 + star z * (-(1 + z) / (1 + star z)) * u ≠ 0 := by
    have hn : ‖(1 + z) / (1 + star z)‖ = 1 := by
      rw [norm_div, show 1 + star z = star (1 + z) by simp, norm_star, div_self (norm_ne_zero_iff.2 h2)]
    refine fun h => ?_
    have h5 : ‖star z * (-(1 + z) / (1 + star z)) * u‖ = 1 := by
      rw [show star z * (-(1 + z) / (1 + star z)) * u = -1 by linear_combination h, norm_neg, norm_one]
    rw [norm_mul, norm_mul, neg_div, norm_neg, hn, mul_one] at h5
    nlinarith [norm_nonneg (star z), norm_nonneg u]
  have hD : (1 + star z) - star z * (1 + z) * u ≠ 0 := by
    have : (1 + star z) - star z * (1 + z) * u = (1 + star z) * (1 + star z * (-(1 + z) / (1 + star z)) * u) := by field_simp; ring
    rw [this]; exact mul_ne_zero h4 hN
  have eL : rootMap z u = (z * (1 + star z) - (1 + z) * u) / ((1 + star z) - star z * (1 + z) * u) := by
    unfold S49.rootMap
    rw [div_eq_div_iff hN hD]; field_simp; ring
  have eK : 1 - rootMap z u = ((1 - z) * (1 + star z) + u * (1 + z) * (1 - star z)) / ((1 + star z) - star z * (1 + z) * u) := by
    rw [eL, eq_div_iff hD, sub_mul, div_mul_cancel₀ _ hD]; ring
  have eP : 1 + rootMap z u = ((1 + z) * (1 + star z) * (1 - u)) / ((1 + star z) - star z * (1 + z) * u) := by
    rw [eL, eq_div_iff hD, add_mul, div_mul_cancel₀ _ hD]; ring
  have l : uncayley (rootMap z u) = Complex.I * ((1 + z) * (1 + star z) * (1 - u)) / ((1 - z) * (1 + star z) + u * (1 + z) * (1 - star z)) := by
    show Complex.I * (1 + rootMap z u) / (1 - rootMap z u) = _
    rw [eK, eP, ← mul_div_assoc, div_div_div_cancel_right₀ hD]
  rw [l, rootH_eq, ed, star_unc]
  unfold uncayley
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  rw [div_eq_div_iff hK (div_ne_zero (mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) hK) (mul_ne_zero h1 h3))]
  field_simp

theorem yy_unc {z : ℂ} (hz : ‖z‖ < 1) : yy (uncayley z) = farEnd z := by
  have ne : ∀ y : ℂ, ‖y‖ < 1 → 1 - y ≠ 0 ∧ 1 + y ≠ 0 := fun y hy => by
    constructor
    · intro h; rw [← sub_eq_zero.1 h, norm_one] at hy; exact lt_irrefl _ hy
    · intro h; rw [show y = -1 by linear_combination h, norm_neg, norm_one] at hy; exact lt_irrefl _ hy
  obtain ⟨h1, h2⟩ := ne z hz
  obtain ⟨h3, h4⟩ := ne (star z) (by rwa [norm_star])
  unfold yy farEnd
  rw [star_unc]
  unfold uncayley
  have := Complex.I_ne_zero
  field_simp

/-! ## The field on the half-plane, with maximum zero -/

def Xw (γ : ℝ) (ω : StripNoise) : HField := chg γ hWin Complex.log (stripShape γ ω)

theorem measurable_Xw (γ : ℝ) : Measurable (Xw γ) := (measurable_chg γ S06P9.conf_log).comp (P90.measurable_stripShape γ)

theorem Xw_bead (hγ : γ ∈ Ioo (0 : ℝ) 2) : ∀ᵐ ω ∂stripNoiseLaw, Xw γ ω = P90.bead γ ω := by
  filter_upwards [P90.strip_bead hγ] with ω h
  unfold Xw; rw [← h]; exact S06P9.ofStrip_toStrip γ _

theorem Xw_good (hγ : γ ∈ Ioo (0 : ℝ) 2) : ∀ᵐ ω ∂stripNoiseLaw, Sk03.AreaGood γ (Xw γ ω) := by
  have h : ∀ᵐ h ∂stripNoiseLaw.map (P90.bead γ), Sk03.AreaGood γ h := S05M4.ae_area hγ (S26TR16.zero_loc γ _)
  filter_upwards [ae_of_ae_map (P90.aem_bead γ) h, Xw_bead hγ] with ω h1 h2
  rwa [h2]

/-- The bead measure on the samples. -/
theorem bead_lint2 (hγ : γ ∈ Ioo (0 : ℝ) 2) {F : HField → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ h, F h ∂beadMeasure γ (Q γ - γ) =
      ∫⁻ ω, (∫⁻ m : ℝ, ENNReal.ofReal ((Q γ - γ) * Real.exp (-((Q γ - γ) * m))) * F (IGBlueprint.shift (Xw γ ω) m)) ∂stripNoiseLaw := by
  have hb := SRO3.aemeasurable_beadOf (U := hWin) latH γ zero_le_two (Q γ - γ)
  have hd : wedgeDrift γ 2 = Q γ - γ := P90.wedge_drift hγ
  unfold beadMeasure
  have hFb : AEMeasurable (fun a => F (beadOf γ (Q γ - γ) 2 a)) ((fieldSample hWin latH).prod (maxInt 2 (Q γ - γ))) := hF.comp_aemeasurable hb
  rw [lintegral_map' hF.aemeasurable hb, lintegral_prod _ hFb]
  refine lintegral_congr_ae ?_
  filter_upwards [SRO3.ae_good_sample latH, Xw_bead hγ] with ω h1 h2
  have e : ∀ m, beadOf γ (Q γ - γ) 2 (ω, m) = IGBlueprint.shift (Xw γ ω) m := fun m => by
    rw [h2]
    show _ = IGBlueprint.shift (beadOf γ (wedgeDrift γ 2) 2 (ω, 0)) m
    rw [S04C3.bead_shift zero_le_two h1, zero_add, hd]
  simp only [e]
  have mF : Measurable fun m : ℝ => F (IGBlueprint.shift (Xw γ ω) m) := hF.comp (measurable_shift2.comp (measurable_const.prodMk measurable_id))
  unfold maxInt
  rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) mF]
  refine lintegral_congr fun m => ?_
  simp only [Pi.mul_apply]
  congr 3
  · ring
  · congr 1; ring

variable {Φ : PField × ℂ → ℝ≥0∞}

theorem mkA_shift (γ : ℝ) (Φ : PField × ℂ → ℝ≥0∞) (h : HField) (m : ℝ) (w : ℂ) :
    mkA γ Φ (IGBlueprint.shift h m, w) = Φ (IGBlueprint.shift (Tm γ (h, w)) m, yy w) := by
  unfold mkA Tm
  try simp only []
  rw [S08J.chg_shift (conf_rootH (sw_im w)) h m]

theorem area_int (hγ : γ ∈ Ioo (0 : ℝ) 2) {h : HField} (H : Sk03.AreaGood γ h) (m : ℝ) (f : ℂ → ℝ≥0∞) :
    ∫⁻ w, f w ∂qArea γ (IGBlueprint.shift h m) = ENNReal.ofReal (Real.exp (γ * m)) * ∫⁻ w, f w ∂qArea γ h := by
  have e : qArea γ (IGBlueprint.shift h m) = ENNReal.ofReal (Real.exp (γ * m)) • qArea γ h := by
    ext B _
    rw [(S09D2.area_shift hγ H m B).2]; rfl
  rw [e, lintegral_smul_measure]; rfl

/-! ## The disk of fixed perimeter -/

/-- The constant which gives the perimeter `l`. -/
def ms (γ l : ℝ) (ω : StripNoise) : ℝ := perimeterShift γ (l / boundaryScale γ) (initialPerimeter γ ω)

theorem state_field (hγ : Subcritical γ) (l : ℝ) (ω : StripNoise) :
    P601.halfOf γ (diskState γ (diskField γ l ω)) = IGBlueprint.shift (Xw γ ω) (ms γ l ω) := by
  have e : shapePerimeter γ ω = initialPerimeter γ ω := by
    unfold shapePerimeter initialPerimeter stripLengthInitial; simp [hγ.2.ne]
  show chg γ hWin Complex.log (IGBlueprint.shift (stripShape γ ω) (perimeterShift γ (l / boundaryScale γ) (shapePerimeter γ ω))) = _
  rw [S08J.chg_shift S06P9.conf_log, e]; rfl

theorem measurable_unc : Measurable uncayley := by unfold uncayley; fun_prop

/-- The disk of a sample. -/
def sm (γ l : ℝ) (ω : S04.StripNoise) : S04.DiskState := S04.diskState γ (S04.diskField γ l ω)
theorem meas_sample (γ l : ℝ) : Measurable (sm γ l) := (P101.measurable_state γ).of_uncurry_left (x := l)

theorem disk_map (hγ : Subcritical γ) (l : ℝ) : diskLaw γ l = (diskTilt γ).map (sm γ l) := by
  unfold diskLaw; rw [P91.shapeLaw_eq hγ.2.ne]; rfl

theorem sm_field (hγ : Subcritical γ) (l : ℝ) (ω : StripNoise) : P601.halfOf γ (sm γ l ω) = IGBlueprint.shift (Xw γ ω) (ms γ l ω) := state_field hγ l ω

theorem ae_sample (hγ : Subcritical γ) {l : ℝ} {P : DiskState → Prop} (h : ∀ᵐ d ∂diskLaw γ l, P d) :
    ∀ᵐ ω ∂diskTilt γ, P (sm γ l ω) := by
  rw [disk_map hγ] at h
  exact ae_of_ae_map (meas_sample γ l).aemeasurable h

theorem meas_halfOf (γ : ℝ) : Measurable (P601.halfOf γ) := (measurable_chg γ S06P9.conf_log).comp measurable_fst

/-- The functional of a marked disk, read on the half-plane. -/
def gd (γ : ℝ) (G : PField × ℂ → ℝ≥0∞) (d : DiskState × ℂ) : ℝ≥0∞ := mkA γ G (P601.halfOf γ d.1, uncayley d.2)

variable {G : PField × ℂ → ℝ≥0∞}

theorem meas_gd (hG : Measurable G) (γ : ℝ) : Measurable (gd γ G) :=
  (measurable_mkA hG γ).comp (((meas_halfOf γ).comp measurable_fst).prodMk (measurable_unc.comp measurable_snd))

theorem disc_Tm (γ : ℝ) (d : DiskState × ℂ) (hd : ‖d.2‖ < 1) : discOf γ d = Tm γ (P601.halfOf γ d.1, uncayley d.2) := by
  have hw : 0 < (uncayley d.2).im := P88.conf_uncayley.maps (P88.mem_disk.2 hd)
  unfold Tm P601.halfOf discOf
  simp only [sw_eq hw]
  rw [chg_comp γ S06P9.conf_log (conf_rootH hw)]
  exact S03S2.chg_congr' γ (fun u hu => by
    show Complex.log _ = Complex.log _
    rw [chart_id hd (mem_p.1 hu).2]) _

theorem disc_gd (hγ : Subcritical γ) (l : ℝ) (G : PField × ℂ → ℝ≥0∞) :
    ∫⁻ d, G (discOf γ d, farEnd d.2) ∂markedDisk γ l = ∫⁻ d, gd γ G d ∂markedDisk γ l := by
  refine lintegral_congr_ae ?_
  filter_upwards [P601.below_mark_inside (l := l) hγ] with d hd
  unfold gd mkA
  rw [disc_Tm γ d hd, yy_unc hd]

/-- The integral over the mark. -/
def Td (γ : ℝ) (G : PField × ℂ → ℝ≥0∞) (d : DiskState) : ℝ≥0∞ := ∫⁻ z, gd γ G (d, z) ∂(d.2.1 : Measure ℂ)

theorem meas_Td (hG : Measurable G) (γ : ℝ) : Measurable (Td γ G) := P607.measurable_finite_integral measurable_snd.fst (meas_gd hG γ)

theorem marked_Td (hG : Measurable G) (γ l : ℝ) : ∫⁻ d, gd γ G d ∂markedDisk γ l = ∫⁻ d, Td γ G d ∂diskLaw γ l := by
  unfold markedDisk
  rw [Measure.lintegral_bind (P607.measurable_finite_graph measurable_snd.fst).aemeasurable (meas_gd hG γ).aemeasurable]
  exact lintegral_congr fun d => lintegral_map (meas_gd hG γ) measurable_prodMk_left

/-- The integral over the mark, on the samples. -/
def Rd (γ l : ℝ) (G : PField × ℂ → ℝ≥0∞) (ω : StripNoise) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (γ * ms γ l ω)) *
  ∫⁻ w, G (IGBlueprint.shift (Tm γ (Xw γ ω, w)) (ms γ l ω), yy w) ∂qArea γ (Xw γ ω)

theorem meas_cayley : Measurable S04.cayley := by unfold S04.cayley; fun_prop

theorem Td_field (hγ : Subcritical γ) (hG : Measurable G) {d : DiskState} (hd : P601.BelowReady γ d) :
    Td γ G d = (ENNReal.ofReal (2 * (2 - γ)))⁻¹ * ∫⁻ w, mkA γ G (P601.halfOf γ d, w) ∂qArea γ (P601.halfOf γ d) := by
  have ea := P104.state_area hγ hd.2.1
  rw [← hd.1] at ea
  have eh : Anc6.ofStrip γ d.1 = P601.halfOf γ d := rfl
  rw [eh] at ea
  unfold Td
  rw [ea]
  unfold P104.AM
  have mg : Measurable fun z => gd γ G (d, z) := (meas_gd hG γ).comp measurable_prodMk_left
  rw [lintegral_smul_measure, smul_eq_mul, lintegral_map mg meas_cayley]
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [ae_iff.2 (area_props γ (P601.halfOf γ d)).1] with w hw
  unfold gd
  rw [P88.uncayley_cayley (le_of_lt hw)]

theorem Td_sample (hγ : Subcritical γ) (l : ℝ) (hG : Measurable G) :
    ∀ᵐ ω ∂diskTilt γ, Td γ G (sm γ l ω) = (ENNReal.ofReal (2 * (2 - γ)))⁻¹ * Rd γ l G ω := by
  have hm := P90.sub_mem hγ
  filter_upwards [ae_sample hγ (P601.below_ready hγ l), (P90.tilt_ac γ).ae_le (Xw_good hm)] with ω h1 h2
  rw [Td_field hγ hG h1, sm_field hγ, area_int hm h2]
  unfold Rd
  simp only [mkA_shift]

theorem meas_Rd (hγ : Subcritical γ) (l : ℝ) (hG : Measurable G) : AEMeasurable (Rd γ l G) (diskTilt γ) := by
  have h : AEMeasurable (fun ω => ENNReal.ofReal (2 * (2 - γ)) * Td γ G (sm γ l ω)) (diskTilt γ) :=
    (((meas_Td hG γ).comp (meas_sample γ l)).const_mul _).aemeasurable
  refine h.congr ((Td_sample hγ l hG).mono fun ω hω => ?_)
  have h0 : ENNReal.ofReal (2 * (2 - γ)) ≠ 0 := (ENNReal.ofReal_pos.2 (by linarith [hγ.2])).ne'
  simp only [hω]
  rw [← mul_assoc, ENNReal.mul_inv_cancel h0 ENNReal.ofReal_ne_top, one_mul]

theorem tilt_lint (hγ : Subcritical γ) {R : StripNoise → ℝ≥0∞} (mR : AEMeasurable R (diskTilt γ)) :
    ∫⁻ ω, R ω ∂diskTilt γ = (perimeterMoment γ)⁻¹ * ∫⁻ ω, perimeterPower γ ω * R ω ∂stripNoiseLaw := by
  have mV := P90.measurable_power γ
  have hM := P90.moment_pos (P90.sub_mem hγ)
  unfold diskTilt at mR ⊢
  rw [lintegral_withDensity_eq_lintegral_mul₀' (mV.div_const _).aemeasurable mR, ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hM.1.ne')]
  refine lintegral_congr fun ω => ?_
  simp only [Pi.mul_apply]
  rw [div_eq_mul_inv, mul_comm (perimeterPower γ ω), mul_assoc]

/-- The marked disk on the samples. -/
theorem disk_lint (hγ : Subcritical γ) (l : ℝ) (hG : Measurable G) :
    ∫⁻ d, G (discOf γ d, farEnd d.2) ∂markedDisk γ l =
      (ENNReal.ofReal (2 * (2 - γ)))⁻¹ * ((perimeterMoment γ)⁻¹ * ∫⁻ ω, perimeterPower γ ω * Rd γ l G ω ∂stripNoiseLaw) := by
  rw [disc_gd hγ, marked_Td hG, disk_map hγ, lintegral_map (meas_Td hG γ) (meas_sample γ l), lintegral_congr_ae (Td_sample hγ l hG),
    lintegral_const_mul' _ _ (P104.cA_ne hγ).2, tilt_lint hγ (meas_Rd hγ l hG)]

/-- What holds for the tilted samples holds for all samples. -/
theorem tilt_ae (hγ : Subcritical γ) {P : StripNoise → Prop} (h : ∀ᵐ ω ∂diskTilt γ, P ω) : ∀ᵐ ω ∂stripNoiseLaw, P ω := by
  have hm := P90.sub_mem hγ
  unfold diskTilt at h
  rw [ae_withDensity_iff ((P90.measurable_power γ).div_const _)] at h
  filter_upwards [h, P90.perimeter_bead hm] with ω h1 h2
  refine h1 ?_
  have h3 : 0 < initialPerimeter γ ω := by rw [h2.2]; exact ENNReal.ofReal_pos.2 (div_pos h2.1 (P90.gap_pos hm))
  exact (ENNReal.div_pos (ENNReal.rpow_pos h3 (by rw [h2.2]; exact ENNReal.ofReal_ne_top)).ne' (P90.moment_pos hm).2.ne).ne'

end CriticalFK.P603
