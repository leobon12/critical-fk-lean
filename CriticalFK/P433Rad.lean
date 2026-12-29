import CriticalFK.P433Far

/-! P433, part L: fields with a lateral part and any continuous radial path: good events, dilations, comparison of paths. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.For MoT.S03F1 MoT.Sk24t
open MoT.S04L4 (dil)
open scoped ENNReal NNReal
namespace CriticalFK.P433

variable {η : ℝ}

/-- A good lateral field. -/
structure LG (η : ℝ) (Y : HField) : Prop where
  edge : Sk03.EdgeGood η {0}ᶜ (latField η Y)
  area : Sk03.AreaGood η (latField η Y)

abbrev rd (η : ℝ) (P : ℝ → ℝ) (Y : HField) : HField := radField η P Y

theorem cont_plog {P : ℝ → ℝ} (hP : Continuous P) : ContinuousOn (fun z : ℂ => P (Real.log ‖z‖)) (points hWin ∪ onLine {0}ᶜ) := by
  refine hP.comp_continuousOn (continuous_norm.continuousOn.log fun z hz => norm_ne_zero_iff.2 ?_)
  rcases hz with hz | ⟨x, hx, rfl⟩
  · rintro rfl
    have h : 0 < (0 : ℂ).im := hz
    simp at h
  · exact Complex.ofReal_ne_zero.2 hx

theorem rd_eq {P : ℝ → ℝ} (hP : Continuous P) (Y : HField) : rd η P Y = latField η Y + regular hWin fun z => P (Real.log ‖z‖) := by
  have c1 := (cont_plog hP).mono (subset_union_left (t := onLine {0}ᶜ))
  have c0 : ContinuousOn (fun z : ℂ => 0 - Q η * Real.log ‖z‖) (points hWin) :=
    continuousOn_const.sub (continuousOn_const.mul (S24N15A.cont_lg le_rfl))
  unfold rd latField radField
  rw [add_assoc, ← S03S2.reg_add (S03S2.loc_cont c0) (S03S2.loc_cont c1)]
  exact congrArg _ (S03S2.reg_congr fun z _ => by ring)

theorem rd_edge (hη : η ∈ Ioo (0 : ℝ) 2) {P : ℝ → ℝ} (hP : Continuous P) {Y : HField} (H : LG η Y) :
    Sk03.EdgeGood η {0}ᶜ (rd η P Y) ∧ ln η (rd η P Y) =
      (ln η (latField η Y)).withDensity fun x => ENNReal.ofReal (Real.exp (η / 2 * P (Real.log |x|))) := by
  have h := Sk03.A2d_of hη S03A6B.flat0 H.edge (cont_plog hP)
  rw [← rd_eq hP] at h
  refine ⟨h.1, ?_⟩
  have h2 := h.2
  rw [eL0, eL0] at h2
  rw [ln_lt hη, ln_lt hη, h2, withDensity_smul_measure]
  simp only [Complex.norm_real, Real.norm_eq_abs]

theorem rd_area (hη : η ∈ Ioo (0 : ℝ) 2) {P : ℝ → ℝ} (hP : Continuous P) {Y : HField} (H : LG η Y) :
    Sk03.AreaGood η (rd η P Y) ∧ ar η (rd η P Y) =
      (ar η (latField η Y)).withDensity fun z => ENNReal.ofReal (Real.exp (η * P (Real.log ‖z‖))) := by
  have h := S03A2M.area_add hη H.area ((cont_plog hP).mono subset_union_left)
  rw [← rd_eq hP] at h
  exact ⟨h.1, by rw [ar_lt hη h.1, ar_lt hη H.area, h.2, withDensity_smul_measure]⟩

/-- Comparison of two paths on a set. -/
theorem rd_len_le (hη : η ∈ Ioo (0 : ℝ) 2) {P P' : ℝ → ℝ} (hP : Continuous P) (hP' : Continuous P') {Y : HField} (H : LG η Y) {c : ℝ}
    {B : Set ℝ} (hB : MeasurableSet B) (h : ∀ x ∈ B, P (Real.log |x|) ≤ P' (Real.log |x|) + c) :
    ln η (rd η P Y) B ≤ ENNReal.ofReal (Real.exp (η / 2 * c)) * ln η (rd η P' Y) B := by
  have hm : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (η / 2 * P' (Real.log |x|))) := by
    have := hP'.measurable; fun_prop
  rw [(rd_edge hη hP H).2, (rd_edge hη hP' H).2, withDensity_apply _ hB, withDensity_apply _ hB, ← lintegral_const_mul _ hm]
  refine setLIntegral_mono (hm.const_mul _) fun x hx => ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have := mul_le_mul_of_nonneg_left (h x hx) (show 0 ≤ η / 2 by linarith [hη.1])
  linarith

theorem rd_area_le (hη : η ∈ Ioo (0 : ℝ) 2) {P P' : ℝ → ℝ} (hP : Continuous P) (hP' : Continuous P') {Y : HField} (H : LG η Y) {c : ℝ}
    {B : Set ℂ} (hB : MeasurableSet B) (h : ∀ z ∈ B, P (Real.log ‖z‖) ≤ P' (Real.log ‖z‖) + c) :
    ar η (rd η P Y) B ≤ ENNReal.ofReal (Real.exp (η * c)) * ar η (rd η P' Y) B := by
  have hm : Measurable fun z : ℂ => ENNReal.ofReal (Real.exp (η * P' (Real.log ‖z‖))) := by
    have := hP'.measurable; fun_prop
  rw [(rd_area hη hP H).2, (rd_area hη hP' H).2, withDensity_apply _ hB, withDensity_apply _ hB, ← lintegral_const_mul _ hm]
  refine setLIntegral_mono (hm.const_mul _) fun x hx => ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have := mul_le_mul_of_nonneg_left (h x hx) hη.1.le
  linarith

/-- A dilation of the field moves the path. -/
theorem rd_dil {P : ℝ → ℝ} (hP : Continuous P) (T : ℝ) (Y : HField) :
    chg η hWin (mulChart (Real.exp T)) (rd η P Y) = rd η (fun s => P (s + T)) (dil hWin T Y) := by
  have h0 := Real.exp_pos T
  have hc := conf_mul_half h0
  have c1 : ContinuousOn (fun z : ℂ => P (Real.log ‖z‖) - Q η * Real.log ‖z‖) (points hWin) :=
    ((cont_plog hP).mono subset_union_left).sub (continuousOn_const.mul (S24N15A.cont_lg le_rfl))
  have c2 : ContinuousOn (fun z : ℂ => P (Real.log ‖mulChart (Real.exp T) z‖) - Q η * Real.log ‖mulChart (Real.exp T) z‖) (points hWin) :=
    c1.comp hc.diff.continuousOn hc.maps
  show chg η hWin (mulChart (Real.exp T)) (Y + regular hWin _) = _
  rw [S03S2.chg_add η hc _ c1, S11ZA2.chg_dil]
  unfold rd radField shift
  rw [add_assoc, ← S03S2.reg_add (f := fun _ => Q η * T) (S03S2.loc_cont continuousOn_const) (S03S2.loc_cont c2)]
  refine congrArg _ (S03S2.reg_congr fun z hz => ?_)
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 fun h => by
    have h1 : 0 < z.im := hz
    rw [h] at h1; exact lt_irrefl _ h1
  have el : Real.log ‖mulChart (Real.exp T) z‖ = Real.log ‖z‖ + T := by
    show Real.log ‖((Real.exp T : ℝ) : ℂ) * z‖ = _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0.le, Real.log_mul h0.ne' hz0.ne', Real.log_exp]; ring
  rw [el]; ring

theorem LG.dil (hη : η ∈ Ioo (0 : ℝ) 2) {Y : HField} (H : LG η Y) (T : ℝ) : LG η (dil hWin T Y) := by
  have e : latField η (MoT.S04L4.dil hWin T Y) = chg η hWin (mulChart (Real.exp T)) (latField η Y) :=
    (rd_dil (P := fun _ => 0) continuous_const T Y).symm
  refine ⟨?_, ?_⟩
  · rw [e]; exact (S03A4.edge_chart hη S05M4.flat0 H.edge (S05M4.chart_half (Real.exp_pos T))).2.2.1
  · rw [e]; exact (S03A4.area_chart hη H.area (conf_mul_half (Real.exp_pos T))).1

theorem rd_len_dil (hη : η ∈ Ioo (0 : ℝ) 2) {P : ℝ → ℝ} (hP : Continuous P) {Y : HField} (H : LG η Y) (T : ℝ) :
    ln η (rd η (fun s => P (s + T)) (dil hWin T Y)) = (ln η (rd η P Y)).map fun x => Real.exp (-T) * x := by
  have h0 := Real.exp_pos T
  have H1 := (rd_edge hη hP H).1
  obtain ⟨-, -, e1, e2⟩ := S03A4.edge_chart hη S05M4.flat0 H1 (S05M4.chart_half h0)
  have hm : Measurable fun x : ℝ => Real.exp (-T) * x := measurable_const.mul measurable_id
  rw [← rd_dil hP, ln_lt hη, ln_lt hη, Measure.map_smul (hf := hm.aemeasurable)]
  congr 1
  have z0 : ∀ {k : HField}, Sk03.EdgeGood η {0}ᶜ k → qLen η k {0} = 0 := fun {k} h => by
    have := h.lim.1; rwa [eL0, compl_compl] at this
  ext B hB
  have hB' : MeasurableSet (B ∩ {0}ᶜ) := hB.inter (measurableSet_singleton 0).compl
  have r : ∀ (μ : Measure ℝ), μ {0} = 0 → ∀ S : Set ℝ, μ S = μ (S ∩ {0}ᶜ) := fun μ h S =>
    P98.inter_eq (by rw [compl_compl]; exact h) S
  have h3 := e2 (B ∩ {0}ᶜ) inter_subset_right hB'
  rw [eL0, eL0] at h3
  rw [Measure.map_apply hm hB, r _ (z0 e1) B, h3, r _ (z0 H1) ((fun x : ℝ => Real.exp (-T) * x) ⁻¹' B)]
  congr 1
  ext x
  have hne : Real.exp T * Real.exp (-T) = 1 := by rw [← Real.exp_add]; simp
  constructor
  · rintro ⟨y, ⟨hy, hy0⟩, rfl⟩
    refine ⟨?_, mul_ne_zero h0.ne' hy0⟩
    show Real.exp (-T) * (Real.exp T * y) ∈ B
    rwa [← mul_assoc, mul_comm (Real.exp (-T)), hne, one_mul]
  · rintro ⟨hx, hx0⟩
    refine ⟨Real.exp (-T) * x, ⟨hx, mul_ne_zero (Real.exp_pos _).ne' hx0⟩, ?_⟩
    show Real.exp T * (Real.exp (-T) * x) = x
    rw [← mul_assoc, hne, one_mul]

theorem rd_area_dil (hη : η ∈ Ioo (0 : ℝ) 2) {P : ℝ → ℝ} (hP : Continuous P) {Y : HField} (H : LG η Y) (T : ℝ) :
    ar η (rd η (fun s => P (s + T)) (dil hWin T Y)) = (ar η (rd η P Y)).map fun z => ((Real.exp (-T) : ℝ) : ℂ) * z := by
  have h0 := Real.exp_pos T
  have H1 := (rd_area hη hP H).1
  have hc := conf_mul_half h0
  obtain ⟨e1, e2⟩ := S03A4.area_chart hη H1 hc
  have hm : Measurable fun z : ℂ => ((Real.exp (-T) : ℝ) : ℂ) * z := measurable_const.mul measurable_id
  rw [← rd_dil hP, ar_lt hη e1, ar_lt hη H1, Measure.map_smul (hf := hm.aemeasurable)]
  congr 1
  have hne : ((Real.exp T : ℝ) : ℂ) * ((Real.exp (-T) : ℝ) : ℂ) = 1 := by rw [← Complex.ofReal_mul, ← Real.exp_add]; simp
  ext B hB
  rw [Measure.map_apply hm hB, P98.inter_eq e1.lim.1 B, e2 _ inter_subset_right (hB.inter hWin.isOpen.measurableSet),
    P98.inter_eq H1.lim.1 ((fun z : ℂ => ((Real.exp (-T) : ℝ) : ℂ) * z) ⁻¹' B)]
  congr 1
  ext z
  constructor
  · rintro ⟨y, ⟨hy, hy0⟩, rfl⟩
    refine ⟨?_, hc.maps hy0⟩
    show ((Real.exp (-T) : ℝ) : ℂ) * (((Real.exp T : ℝ) : ℂ) * y) ∈ B
    rwa [← mul_assoc, mul_comm ((Real.exp (-T) : ℝ) : ℂ), hne, one_mul]
  · rintro ⟨hx, hx0⟩
    refine ⟨((Real.exp (-T) : ℝ) : ℂ) * z, ⟨hx, (conf_mul_half (Real.exp_pos (-T))).maps hx0⟩, ?_⟩
    show ((Real.exp T : ℝ) : ℂ) * (((Real.exp (-T) : ℝ) : ℂ) * z) = z
    rw [← mul_assoc, hne, one_mul]

/-- The lateral fields are good. -/
theorem ae_LG (hη : η ∈ Ioo (0 : ℝ) 2) : ∀ᵐ Y ∂gaussField hWin latH, LG η Y := by
  filter_upwards [P98.lat_edge_good_ae hη, P98.lat_area_good hη] with Y h1 h2
  exact ⟨P98.lat_edge_good hη h1, P98.lat_good hη h2⟩

end CriticalFK.P433
