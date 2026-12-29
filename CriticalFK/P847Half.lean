import CriticalFK.P604Harm
import CriticalFK.P604Defs
import CriticalFK.P08L24Identification

/-! P847: the area of a unit band for the lateral field of the disk against the one of the plane; all places of the band have the same law. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open MoT.S03A9A MoT.Sk03
open scoped ENNReal NNReal
namespace CriticalFK.P847
open S01 S49 P604

/-- Infimum of the masses of a unit strip of the plane. -/
def istrip (g : ℕ → ℝ) (x : ℝ) (Y : PlaneField) : ℝ≥0∞ := ⨅ n, F12.normalizedStripMass (g n) x Y

theorem measurable_istrip (g : ℕ → ℝ) (x : ℝ) : Measurable (istrip g x) := Measurable.iInf fun n => P08.strip_mass_measurable (g n) x

/-- The law of the infimum does not depend on the place. -/
theorem istrip_moment {g : ℕ → ℝ} (hg : ∀ n, g n ∈ Ioo (0 : ℝ) 2) {q : ℝ} (hq : 0 < q) (x y : ℝ) :
    ∫⁻ Y, istrip g y Y ^ (-q) ∂gaussField ⊤ latC ≤ ∫⁻ Y, istrip g x Y ^ (-q) ∂gaussField ⊤ latC := by
  have hi := S03F3.symm_plane.1 (Real.exp (y - x) : ℂ) (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne')
  change HasLawOn (gaussField ⊤ latC) (S03F1.comp ⊤ (S03A6B.dil (Real.exp (y - x)))) (gaussField ⊤ latC) at hi
  have hm := (measurable_istrip g x).pow_const (-q)
  conv_rhs => rw [← hi.2, lintegral_map' hm.aemeasurable hi.1]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_all_iff.2 fun n => P08.lateral_area_good (hg n)] with Y hY
  exact neg_antitone hq (iInf_mono fun n => P08.strip_dilation_le (hg n) x y (hY n))

theorem band_eq (s : ℝ) (hs : 1 ≤ s) : P604.band s = Anc.band (-s - 1) := by
  ext u
  constructor
  · rintro ⟨h0, -, h1, h2⟩
    have hn : 0 < ‖u‖ := norm_pos_iff.2 h0
    exact ⟨(Real.le_log_iff_exp_le hn).1 (by linarith), (Real.log_le_iff_le_exp hn).1 (by linarith)⟩
  · intro hu
    have h := P08.band_log hu
    have hn : 0 < ‖u‖ := (Real.exp_pos _).trans_le hu.1
    exact ⟨norm_pos_iff.1 hn, (Real.log_neg_iff hn).1 (by linarith [h.2]), by linarith [h.2], by linarith [h.1]⟩

theorem p_le_del : pWin ≤ deletedPlane := fun u hu => by
  have h : u ∈ points deletedPlane := by
    rw [S03A6B.points_del]; exact norm_pos_iff.1 (P603.mem_p.1 hu).1
  exact h

theorem band_p {s : ℝ} (hs : 1 ≤ s) : Anc.band (-s - 1) ⊆ points pWin := fun u hu => by
  rw [← band_eq s hs] at hu
  exact P603.mem_p.2 ⟨norm_pos_iff.2 hu.1, hu.2.1⟩

theorem band_rad {s : ℝ} (hs : 1 ≤ s) {u : ℂ} (hu : u ∈ Anc.band (-s - 1)) : ‖u‖ ≤ rad 0 := by
  have h1 : Real.exp (-s - 1 + 1) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
  have h2 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le two_pos (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have h3 : rad 0 = 1 / 2 := by norm_num [rad]
  rw [h3]; exact hu.2.trans (h1.trans h2)

/-- The harmonic part costs only the factor `exp (-2 S)`. -/
theorem half_ge {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {s : ℝ} (hs : 1 ≤ s) {p : LatSample} (H : AreaGood γ (restrictField deletedPlane p.1)) :
    ENNReal.ofReal (Real.exp (-(2 * (absSum (bnd (rad 0)) p.2).toReal))) * F12.normalizedStripMass γ (-s - 1) p.1 ≤
      normalizedChaos γ (charged γ (latG p)) (P604.band s) := by
  have hm := S03A6B.measurableSet_band (-s - 1)
  have hl : ContinuousOn (S03A6B.lg γ) (points deletedPlane) := S03A6B.lg_cont S03A6B.del_ne0
  have HL := (S03A2M.area_add hγ H hl).1
  rw [← S03A6B.latField_eq] at HL
  have HP := (S03A4.area_chart hγ HL (S03S2.conf_incl p_le_del)).1
  rw [S03S2.chg_incl γ p_le_del] at HP
  have e : charged γ (latG p) = restrictField pWin (Anc.latField γ (restrictField deletedPlane p.1)) + regular pWin (harm p.2) := by
    have e1 : (fun u : ℂ => -(Q γ * Real.log ‖u‖)) = S03A6B.lg γ := by funext u; simp [S03A6B.lg]
    rw [S03A6B.latField_eq, S03S2.rest_add p_le_del, S03S2.rest_reg p_le_del (S03S2.loc_cont hl), S03S2.rest_rest p_le_del le_top,
      charged, latG, harmF, e1]
    abel
  rw [band_eq s hs, e]
  change _ ≤ (ENNReal.ofReal (2 * (2 - γ)))⁻¹ * qArea γ _ _
  rw [(S03A2M.area_add hγ HP (cont_harm_p p.2)).2, F12.normalizedStripMass, planeArea, P08.restrict_lateral,
    ← S03A10A.area_restr hγ p_le_del HL (band_p hs) hm, ENNReal.div_eq_inv_mul, mul_left_comm]
  refine mul_le_mul_right ?_ _
  refine dens_ge hm fun u hu => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have h1 := harm_le p.2 (band_rad hs hu)
  have h2 : γ * |harm p.2 u| ≤ 2 * (absSum (bnd (rad 0)) p.2).toReal := mul_le_mul hγ.2.le h1 (abs_nonneg _) two_pos.le
  have h3 : -(γ * |harm p.2 u|) ≤ γ * harm p.2 u := by nlinarith [neg_abs_le (harm p.2 u), hγ.1]
  linarith

end CriticalFK.P847
