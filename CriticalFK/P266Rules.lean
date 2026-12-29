import CriticalFK.P46VIdentification
import CriticalFK.P03RealizationAssembly
import CriticalFK.ST4Convergence
import CriticalFK.P60Assembly
import CriticalFK.P02LocalMetric
import SupercriticalLQGUniqueness.Uniqueness.Positivity.Witnesses.AX3

/-! P266: two local rules of one metric agree on the critical sphere; so a constant multiple of the
planar metric gives the same multiple of the sphere metric. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P266
open MoT.S03S2

theorem rules_agree_pinned {D : ST2.DGMetric} {U : Window} {F₁ F₂ : Fld U → U × U → ℝ≥0∞}
    (h₁ : ST2.DGLocalRule D U F₁) (h₂ : ST2.DGLocalRule D U F₂)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → Fld U) (hh : Measurable h) (ρ : Test U) (hρ : (∫ z : ℂ, ρ z) = 1)
    (hac : P.map (fun ω => S01.pin ρ (h ω)) ≪ S01.pinnedReference U ρ)
    (F : ℂ → ℝ) (hF : ContinuousOn F (closure (points U))) :
    ∀ᵐ ω ∂P, F₁ (h ω + regular U F) = F₂ (h ω + regular U F) := by
  let f : C(closure (points U), ℝ) := ⟨_, hF.domRestrict⟩
  obtain ⟨g, hg⟩ := f.exists_extension' isClosed_closure.isClosedEmbedding_subtypeVal
  have hreg : regular U g = regular U F := by
    apply MoT.S03S2.reg_congr
    intro z hz
    exact congrFun hg ⟨z, subset_closure hz⟩
  have hpin : S01.PinnedAC (P.map h) U ρ := by
    refine ⟨le_rfl, hρ, ?_⟩
    simpa only [Lib.N21_2.restrictField_self,
      Measure.map_map (P40.measurable_pin ρ) hh, Function.comp_def] using hac
  have hm := (P02.pinnedAC_iff_modulo_law le_rfl ρ hρ (P.map h)).mp hpin
  simp only [Lib.N21_2.restrictField_self] at hm
  rw [Measure.map_map P02.measurable_moduloConstants hh] at hm
  simp only [Lib.N25_2.restrictField_eq le_top] at hm
  have := P53.wholePlane_probability
  apply P03.universal_reference_transfer_map ρ hρ P h hh S01.wholePlaneLaw
    P40.wholePlaneLaw_normalized.1 hm (fun k => F₁ (k + regular U F) = F₂ (k + regular U F))
  intro Q _ k hk
  have hk' := SupercriticalConformalCovariance.Domain.isGFFPlusCont_addFun_of_measurable
    (LQGMetric.GM.isGFFPlusCont_of_isWholePlaneGFF hk)
    (show Measurable (fun _ : LQGMetric.DistC × ℝ => g) from measurable_const)
  have h3 : ∀ᵐ p ∂Q, F₁ (LQGMetric.restrictTo U (LQGMetric.addFun (k p) g)) =
      F₂ (LQGMetric.restrictTo U (LQGMetric.addFun (k p) g)) := by
    filter_upwards [h₁.2 Q _ hk', h₂.2 Q _ hk'] with p e₁ e₂
    exact e₁.symm.trans e₂
  simpa only [P02.restrictTo_add_regular, hreg] using h3

theorem rules_agree_crit (h6 : S01.P2_6) (h28 : S01.L2_8) {D : ST2.DGMetric} {U : Window}
    {F₁ F₂ : Fld U → U × U → ℝ≥0∞} (h₁ : ST2.DGLocalRule D U F₁) (h₂ : ST2.DGLocalRule D U F₂)
    (hU : ST2.ChartAway (Homeomorph.refl ST2.Sphere) U) :
    ∀ᵐ s ∂(ST2.Pcrit : Measure ST2.State),
      F₁ (restrictField U (ST2.localField 2 s.1)) = F₂ (restrictField U (ST2.localField 2 s.1)) := by
  by_cases hne : (points U).Nonempty
  · have := P46.plane_sample_probability h6
    have hUW := P46.chartAway_regular hU
    have hUD := (subset_closure.trans hUW).trans P54.sampledWindow_le_deleted
    obtain ⟨ρ, hρ⟩ := P40.exists_pin U hne
    have hH : Measurable fun p : S01.ShapeSample × ℂ => restrictField U (P54.normalizedSampleField p) :=
      (Lib.N2_3R.measurable_restrictField hUD).comp P54.measurable_normalizedSampleField
    have ha := rules_agree_pinned h₁ h₂ P54.planeSampleLaw _ hH ρ hρ
      (P46.compact_sample_pinned_ac h6 h28 U hU.1 hUW hne ρ hρ)
      (fun z => -(2 * Real.log ‖z‖)) (P46.cylinder_charge_continuous.mono hUW)
    apply P54.planeSample_ae_state (P46.compact_chart_end_law h6)
    filter_upwards [ha, P46.compact_sample_field h6 U (subset_closure.trans hUW)] with p hpU hp
    rw [hp]; exact hpU
  · exact ae_of_all _ fun _ => funext fun xy => (hne ⟨xy.1, xy.1.2⟩).elim

/-- A multiple of a local rule is a local rule of the multiple. -/
theorem rule_scale {D D' : ST2.DGMetric} {c : ℝ≥0} (hc : 0 < c) (hs : ST4.DGScale c D D') {U : Window}
    {F : Fld U → U × U → ℝ≥0∞} (h : ST2.DGLocalRule D U F) :
    ST2.DGLocalRule D' U fun k p => (c : ℝ≥0∞) * F k p := by
  refine ⟨measurable_pi_iff.mpr fun p => ((measurable_pi_apply p).comp h.1).const_mul _, ?_⟩
  intro Ω _ P _ k hk
  filter_upwards [h.2 P k hk] with ω hω
  funext p
  rw [← hω]
  exact SupercriticalLQGUniqueness.Uniqueness.Positivity.Witnesses.internal_eq_mul_of_dist_scale (D (k ω)) (D' (k ω)) c (by exact_mod_cast hc.ne') ENNReal.coe_ne_top
    (fun x y => hs (k ω) (x, y)) U p

/-! The chain metric. -/

theorem intrinsic_le {D D' : ST2.DGMetric} {H : ST2.HMinusOne} {c : ℝ≥0∞} (h0 : c ≠ 0) (h1 : c ≠ ∞)
    (h : ∀ x y a, ST2.LocalStep D H x y a → ST2.LocalStep D' H x y (c * a)) (x y : ST2.Sphere) :
    ST2.intrinsicDistance D' H x y ≤ c * ST2.intrinsicDistance D H x y := by
  rw [← ENNReal.inv_mul_le_iff h0 h1]
  refine le_iInf fun n => le_iInf fun v => le_iInf fun a => le_iInf fun hx => le_iInf fun hy => le_iInf fun hs => ?_
  rw [ENNReal.inv_mul_le_iff h0 h1, Finset.mul_sum]
  exact iInf_le_of_le n (iInf_le_of_le v (iInf_le_of_le (fun i => c * a i) (iInf_le_of_le hx
    (iInf_le_of_le hy (iInf_le_of_le (fun i hi => h _ _ _ (hs i hi)) le_rfl)))))

theorem intrinsic_scale {D D' : ST2.DGMetric} {H : ST2.HMinusOne} {c : ℝ≥0∞} (h0 : c ≠ 0) (h1 : c ≠ ∞)
    (h : ∀ r : ST2.RationalDisk, ST2.AdmissibleDisk r → ∀ p,
      ST2.dgLocal D' (ST2.diskWindow r) (restrictField (ST2.diskWindow r) (ST2.localField 2 H)) p =
        c * ST2.dgLocal D (ST2.diskWindow r) (restrictField (ST2.diskWindow r) (ST2.localField 2 H)) p)
    (x y : ST2.Sphere) :
    ST2.intrinsicDistance D' H x y = c * ST2.intrinsicDistance D H x y := by
  apply le_antisymm
  · refine intrinsic_le h0 h1 ?_ x y
    rintro x y a ⟨r, hr, u, v, hu, hv, rfl⟩
    exact ⟨r, hr, u, v, hu, hv, (h r hr _).symm⟩
  · have h2 := intrinsic_le (D := D') (D' := D) (H := H) (ENNReal.inv_ne_zero.mpr h1) (ENNReal.inv_ne_top.mpr h0) ?_ x y
    · calc c * ST2.intrinsicDistance D H x y ≤ c * (c⁻¹ * ST2.intrinsicDistance D' H x y) := by gcongr
        _ = _ := by rw [← mul_assoc, ENNReal.mul_inv_cancel h0 h1, one_mul]
    rintro x y a ⟨r, hr, u, v, hu, hv, rfl⟩
    refine ⟨r, hr, u, v, hu, hv, ?_⟩
    rw [h r hr, ← mul_assoc, ENNReal.inv_mul_cancel h0 h1, one_mul]

theorem punctured_dense : Dense ST2.punctured := by
  simpa only [ST2.punctured, ST2.marks, compl_eq_univ_sdiff] using
    (dense_univ.sdiff_finite (finite_range ST2.standardMarks))

/-- The sphere metrics of two proportional planar metrics are proportional. -/
theorem metric_scale (h6 : S01.P2_6) (h28 : S01.L2_8) {ξ : Ioi (0 : ℝ)} {D D' : ST2.DGMetric}
    (hD : ST2.IsCriticalDG ξ D) (hD' : ST2.IsCriticalDG ξ D') {c : ℝ≥0} (hc : 0 < c) (hs : ST4.DGScale c D D')
    {M M' : ST2.HMinusOne → ST2.SphereDistance} (hM : ST2.CompletedMetricRealization ST2.Pcrit D M)
    (hM' : ST2.CompletedMetricRealization ST2.Pcrit D' M') :
    ∀ᵐ s ∂(ST2.Pcrit : Measure ST2.State), M' s.1 = ST4.rescaleMetric c M s.1 := by
  have hr : ∀ᵐ s ∂(ST2.Pcrit : Measure ST2.State), ∀ r : ST2.RationalDisk, ST2.AdmissibleDisk r → ∀ p,
      ST2.dgLocal D' (ST2.diskWindow r) (restrictField (ST2.diskWindow r) (ST2.localField 2 s.1)) p =
        c * ST2.dgLocal D (ST2.diskWindow r) (restrictField (ST2.diskWindow r) (ST2.localField 2 s.1)) p := by
    apply ae_all_iff.mpr
    intro r
    by_cases hr : ST2.AdmissibleDisk r
    · filter_upwards [rules_agree_crit h6 h28 (P03.dgLocal_rule P02.L2_10_of ξ D' hD' (ST2.diskWindow r))
        (rule_scale hc hs (P03.dgLocal_rule P02.L2_10_of ξ D hD (ST2.diskWindow r)))
        (P03.chartAway_admissibleDisk hr)] with s h _ p
      exact congrFun h p
    · exact ae_of_all _ fun _ h => (hr h).elim
  filter_upwards [hr, hM.completion, hM'.completion, hM.intrinsic, hM'.intrinsic] with s h hc1 hc2 hi hi'
  apply ContinuousMap.coe_injective
  apply Continuous.ext_on (punctured_dense.prod punctured_dense)
    (M' s.1).continuous (ST4.rescaleMetric c M s.1).continuous
  intro p hp
  have e := hi' p.1 hp.1 p.2 hp.2
  rw [intrinsic_scale (by exact_mod_cast hc.ne') ENNReal.coe_ne_top h, ← hi p.1 hp.1 p.2 hp.2] at e
  have ht := congrArg ENNReal.toReal e
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (P60.completion_nonneg hc2 _ _),
    ENNReal.toReal_ofReal (P60.completion_nonneg hc1 _ _)] at ht
  exact ht

#print axioms metric_scale
end CriticalFK.P266
