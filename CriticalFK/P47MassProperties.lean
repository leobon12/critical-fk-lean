import CriticalFK.P47Cylinder
import CriticalFK.P47Finite
import CriticalFK.P44Tail

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P47
open S01

theorem measurableSet_cylinderTail (K : ℝ) : MeasurableSet (cylinderTail K) :=
  (measurableSet_singleton (0 : ℂ)).compl.inter
    (measurableSet_lt measurable_const measurable_norm.log.abs)

theorem nearTwo_to_eventually {F : ℝ → Prop} (h : NearTwo F) :
    ∀ᶠ γ in 𝓝[<] (2 : ℝ), F γ := by
  obtain ⟨γ₀, hγ₀, h⟩ := h
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds hγ₀.2),
    eventually_nhdsWithin_of_forall (fun γ (hγ : γ < (2 : ℝ)) => hγ)] with γ h₁ h₂
  exact h γ ⟨h₁, h₂⟩

theorem critical_positiveFinite (hE : S01.E2_1) (hT : S01.U2_3_Tail) :
    ∀ᵐ ω ∂shapeLaw, positiveFinite (criticalTotal ω) := by
  obtain ⟨γ₀, hγ₀, s, hs, C, hC, H⟩ := hT
  have hm := (Measure.measurable_coe (measurableSet_cylinderTail 2)).comp
    (measurable_criticalCylinderMeasure measurable_lateralCritical)
  have hf := ae_finite_of_moment hm hs.1 ((H 2 le_rfl).2.trans_lt ENNReal.ofReal_lt_top)
  filter_upwards [criticalCylinder_good hE P44.U2_2_Coupling_of, hf] with ω hg hf
  exact ⟨goodChaos_total_pos hg.2, finite_of_local_tail hg.2.1 hf⟩

theorem subcritical_good {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) (a : ℝ) :
    ∀ᵐ ω ∂shapeLaw, GoodChaos deletedPlane (shapeMeasure γ a ω) := by
  have hm := (measurable_chargedCylinder (ST2.QGamma γ)).comp measurable_lateralField
  have hd := ae_of_ae_map hm.aemeasurable
    ((MoT.S03A5.diffuse_support hγ).1 _ _ (charged_lateral_locGFF (ST2.QGamma γ)))
  have hfac : positiveFinite (ENNReal.ofReal (2 * (2 - γ)))⁻¹ := by
    refine ⟨ENNReal.inv_pos.mpr ENNReal.ofReal_ne_top, ENNReal.inv_lt_top.mpr ?_⟩
    exact ENNReal.ofReal_pos.mpr (mul_pos (by norm_num) (sub_pos.mpr hγ.2))
  filter_upwards [hd, P44.shapeMeasure_weyl hγ a, P44.radial_starts_ae] with ω hd hw hc
  dsimp only [Function.comp_apply] at hd
  rw [hw]
  apply goodChaos_withDensity
  · refine ⟨normalizedChaos_local hγ.2 _, ?_, ?_⟩
    · intro z
      simp only [cylinderChaos, normalizedChaos, Measure.smul_apply, smul_eq_mul, hd.1 z, mul_zero]
    · intro V hV hVU hne
      exact ENNReal.mul_pos hfac.1.ne' (hd.2 V hVU hV hne).ne'
  · exact (continuousOn_const.mul
      ((P44.radial_continuous hc a).1.comp_continuousOn continuousOn_lognorm)).rexp
  · exact fun _ _ => Real.exp_pos _

theorem subcritical_finite (hT : S01.U2_3_Tail) :
    NearTwo (fun γ => (∀ᵐ ω ∂shapeLaw, positiveFinite (L_gamma γ ω)) ∧
      ∀ᵐ ω ∂shapeLaw, shapeMeasure γ 0 ω univ < ⊤) := by
  obtain ⟨γ₀, hγ₀, s, hs, C, hC, H⟩ := hT
  refine ⟨γ₀, hγ₀, fun γ hγ => ?_⟩
  have hp : γ ∈ Ioo (0 : ℝ) 2 :=
    ⟨(Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).trans (hγ₀.1.trans hγ.1), hγ.2⟩
  have hfin (a : ℝ) (ha : Moment shapeLaw s
      (fun ω => shapeMeasure γ a ω (cylinderTail 2)) < ⊤) :
      ∀ᵐ ω ∂shapeLaw, positiveFinite (shapeMeasure γ a ω univ) := by
    have hm := (Measure.measurable_coe (measurableSet_cylinderTail 2)).comp
      (measurable_shapeMeasure γ a)
    filter_upwards [ae_finite_of_moment hm hs.1 ha, subcritical_good hp a] with ω hf hg
    exact ⟨goodChaos_total_pos hg, finite_of_local_tail hg.1 hf⟩
  exact ⟨hfin _ (((H 2 le_rfl).1 γ hγ).1.trans_lt ENNReal.ofReal_lt_top),
    (hfin _ (((H 2 le_rfl).1 γ hγ).2.trans_lt ENNReal.ofReal_lt_top)).mono fun _ h => h.2⟩

theorem shape_le_lateral {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) (a : ℝ) :
    ∀ᵐ ω ∂shapeLaw, shapeMeasure γ a ω ≤ cylinderChaos γ (lateralField ω) := by
  filter_upwards [P44.shapeMeasure_weyl hγ a] with ω hw
  rw [hw]
  calc _ ≤ (cylinderChaos γ (lateralField ω)).withDensity (fun _ => 1) := by
        apply withDensity_mono
        exact ae_of_all _ fun z => by
          apply ENNReal.ofReal_le_one.mpr
          exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
            (neg_nonpos.mpr hγ.1.le) (radial_nonneg _ _ _))
       _ = _ := by rw [withDensity_const, one_smul]

end CriticalFK.P47
