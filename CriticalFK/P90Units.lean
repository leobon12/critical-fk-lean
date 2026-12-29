import CriticalFK.P90InverseGamma
import CriticalFK.P90Strip
import MoT.S26TR16

/-! P90, U4.1-units: the area law of the ordinary disk and its boundary unit. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.Anc6
open scoped ENNReal NNReal
namespace CriticalFK.P90

open CriticalFK.S04

theorem image_exp : Complex.exp '' points quantumStrip = points hWin := by
  refine (S06O2.conf_exp.maps.image_subset).antisymm fun w hw => ⟨Complex.log w, S06P9.conf_log.maps hw, ?_⟩
  refine Complex.exp_log fun h => ?_
  have : 0 < w.im := hw
  simp [h] at this

theorem area_exp {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) {h : HField} (H : Sk03.AreaGood γ h) :
    qArea γ (toStrip γ h) univ = qArea γ h univ := by
  rw [S13R1.qArea_inter, univ_inter, S13R1.qArea_inter h, univ_inter, toStrip,
    (S03A4.area_chart hγ H S06O2.conf_exp).2 _ Subset.rfl quantumStrip.isOpen.measurableSet, image_exp]

theorem measurable_stripArea (γ : ℝ) : Measurable fun h : StripField => qArea γ h univ :=
  (Measure.measurable_coe MeasurableSet.univ).comp ((S03A2M.choice_borel γ).1 quantumStrip).1

theorem area_strip_disk {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) (l : ℝ) :
    ∀ᵐ h ∂diskAt γ 2 l, qArea γ (toStrip γ h) univ = qArea γ h univ := by
  rw [For.diskAt_eq_resize]
  refine (ae_map_iff (S26TR16.measurable_size γ l).aemeasurable (measurableSet_eq_fun
    ((measurable_stripArea γ).comp (measurable_chg γ S06O2.conf_exp)) (S26TR16.measurable_area γ))).2 ?_
  filter_upwards [S26TR16.seed_good hγ] with h hh
  exact area_exp hγ (S09D2.area_shift hγ hh.1 _ univ).1

theorem subcritical_two {γ : ℝ} (h : Subcritical γ) : γ ∈ Ioo (√2) 2 :=
  ⟨(Real.sqrt_lt_sqrt zero_le_two (by norm_num)).trans h.1, h.2⟩

/-- One positive number gives the area law at all perimeters. -/
theorem exists_scale {γ : ℝ} (h : Subcritical γ) : ∃ b, BoundaryScaleSpec γ b := by
  have hγ := sub_mem h
  have h2 := subcritical_two h
  have hg := gap_pos hγ
  have hr : 0 < 4 / γ ^ 2 := div_pos four_pos (pow_pos hγ.1 2)
  obtain ⟨P, σ, L, hS⟩ := S26TR16.exists_sample h2
  set ρ : ℝ := ‖Lev.whiten σ (Sk26t.corr γ) (0, 1)‖ with hρ
  have hρ0 : 0 < ρ := S26TR16.whiten_pos hS.pos one_pos
  have hs2 : 0 < √2 := Real.sqrt_pos.2 two_pos
  have h1 : (diskAt γ 2 1).map (fun g => qArea γ g univ) = (diskAreaLaw (4 / γ ^ 2) (ρ / √2)).map ENNReal.ofReal := by
    rw [← densLaw_eq hr hρ0]
    exact S26TR16.n26_Tr16 h2 hS one_pos
  refine ⟨√(gap γ / 2) * (ρ / √2), by positivity, fun ℓ hℓ => ?_⟩
  have hl : 0 < gap γ * ℓ := mul_pos hg hℓ
  have hc : 0 < √(gap γ / 2) * ℓ := by positivity
  have hT : Measurable (toStrip γ) := measurable_chg γ S06O2.conf_exp
  have hA := S26TR16.measurable_area γ
  have hN : Measurable fun h : StripField => (stripAreaBelow γ h univ).toReal := by
    show Measurable fun h : StripField => ((ENNReal.ofReal (2 * (2 - γ)))⁻¹ * qArea γ h univ).toReal
    exact ((measurable_stripArea γ).const_mul _).ennreal_toReal
  have hM : Measurable fun x : ℝ≥0∞ => ((ENNReal.ofReal (2 * (2 - γ)))⁻¹ * x).toReal :=
    (measurable_const_mul _).ennreal_toReal
  have hK : Measurable fun x : ℝ≥0∞ => ENNReal.ofReal ((gap γ * ℓ) ^ 2) * x := measurable_const_mul _
  have e1 : initialAreaLaw γ ℓ = ((diskAt γ 2 (gap γ * ℓ)).map fun g => qArea γ g univ).map
      fun x : ℝ≥0∞ => ((ENNReal.ofReal (2 * (2 - γ)))⁻¹ * x).toReal := by
    rw [initialAreaLaw, Measure.map_map hM hA]
    refine (Measure.map_map hN hT).trans (Measure.map_congr ?_)
    filter_upwards [area_strip_disk hγ (gap γ * ℓ)] with h hh
    show ((ENNReal.ofReal (2 * (2 - γ)))⁻¹ * qArea γ (toStrip γ h) univ).toReal = _
    rw [hh]; rfl
  have e2 : (diskAt γ 2 (gap γ * ℓ)).map (fun g => qArea γ g univ) =
      ((diskAt γ 2 1).map fun g => qArea γ g univ).map fun x : ℝ≥0∞ => ENNReal.ofReal ((gap γ * ℓ) ^ 2) * x := by
    rw [(S26TR16.n26_Tr16b h2).1 _ hl, Measure.map_map hK hA]; rfl
  rw [e1, e2, h1, Measure.map_map hK ENNReal.measurable_ofReal, Measure.map_map hM (hK.comp ENNReal.measurable_ofReal),
    show √(gap γ / 2) * (ρ / √2) * ℓ = √(gap γ / 2) * ℓ * (ρ / √2) by ring]
  refine Eq.trans ?_ (areaLaw_scale (4 / γ ^ 2) (div_pos hρ0 hs2) hc)
  refine Measure.map_congr ?_
  have hpos : ∀ᵐ v ∂diskAreaLaw (4 / γ ^ 2) (ρ / √2), 0 < v := by
    rw [diskAreaLaw, ae_withDensity_iff (measurable_areaDensity _ _)]
    exact ae_of_all _ fun v hv => by
      by_contra h
      exact hv (areaDensity_nonpos (not_lt.1 h))
  filter_upwards [hpos] with v hv
  show ((ENNReal.ofReal (2 * gap γ))⁻¹ * (ENNReal.ofReal ((gap γ * ℓ) ^ 2) * ENNReal.ofReal v)).toReal = _
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal hv.le,
    mul_pow (√(gap γ / 2)), Real.sq_sqrt (by positivity)]
  field_simp

theorem scale_unique {γ b c : ℝ} (h : Subcritical γ) (hb : BoundaryScaleSpec γ b) (hc : BoundaryScaleSpec γ c) :
    b = c := by
  have hr : 0 < shape γ := div_pos four_pos (pow_pos (sub_mem h).1 2)
  have e := (hb.2 1 one_pos).symm.trans (hc.2 1 one_pos)
  rw [mul_one, mul_one] at e
  exact areaLaw_injective hr hb.1 hc.1 e

theorem scale_spec {γ : ℝ} (h : Subcritical γ) : BoundaryScaleSpec γ (boundaryScaleBelow γ) := by
  have H := exists_scale h
  rw [boundaryScaleBelow, dite_eq_left H]
  exact H.choose_spec

/-- **U4.1-units**, with no hypotheses. -/
theorem U4_1_units_of : CriticalFK.S04.U4_1_units := by
  intro γ h
  have hr : 0 < shape γ := div_pos four_pos (pow_pos (sub_mem h).1 2)
  have hS := scale_spec h
  refine ⟨⟨_, hS, fun c hc => scale_unique h hc hS⟩, hS, fun s hs =>
    ⟨areaLaw_probability hr hs, areaLaw_gamma _ hs, ?_⟩⟩
  rw [hS.2 _ (div_pos hs hS.1), mul_div_cancel₀ _ hS.1.ne']

end CriticalFK.P90
