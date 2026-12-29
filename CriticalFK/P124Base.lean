import LQGMetric.Assembly.MainFinal
import SmallGammaGeodesics.Core.GMInputs

/-! P124, part 1. One local functional for all fields "whole-plane free field + continuous function".
For a strong metric `D` which is the limit of the normalized LFPP metrics, there are measurable
`F U : 𝒟'(U) → (ℂ → ℂ → [0,∞])` such that, for a normalized whole-plane field `h₀`, almost surely,
SIMULTANEOUSLY for all continuous `f` and all open `U`, `F U ((h₀ + f)|_U) = D_{h₀+f}(·,·;U)`.
(The locality axiom of the library gives a functional which may depend on the law of the field.) -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open LQGMetric LQGMetric.Blueprint LQGMetric.DFGPS LQGMetric.DFGPS.T12
open scoped ENNReal
namespace CriticalFK.P124

/-! ### Unconditional forms of the inputs -/

theorem lem2_8_holds : Lem2_8 := by
  have hKU := SmallGammaGeodesics.GMInputs.dgThm1_5KU_holds
  have hP := SmallGammaGeodesics.GMInputs.dgProp3_21_holds
  have h11 := dddfThm1_1_of_leaves hKU hP (dddfStep1Leaves_of_DG hKU hP)
  exact Q12.lem2_8_proved' h11 (DDDF.dddfThm1_2Sq_of h11 DDDF.P29WN.dddfProp29Sq (dddf554_of_DG hKU))
    DDDF.P29WN.dddfProp29Sq MarkovFinal.lmLem2_1 (DDDF.S6DGKer.dddfEq6_99_of_DG' hKU)

theorem lem2_20_holds : Lem2_20 := by
  have hKU := SmallGammaGeodesics.GMInputs.dgThm1_5KU_holds
  have hP := SmallGammaGeodesics.GMInputs.dgProp3_21_holds
  have h11 := dddfThm1_1_of_leaves hKU hP (dddfStep1Leaves_of_DG hKU hP)
  exact Q12.lem2_20Sq LM.lmCor1_8 h11
    (DDDF.dddfThm1_2Sq_of h11 DDDF.P29WN.dddfProp29Sq (dddf554_of_DG hKU))
    DDDF.P29WN.dddfProp29Sq MarkovFinal.lmLem2_1 (DDDF.S6DGKer.dddfEq1_3_of_DG' hKU hP)
    (DDDF.S6DGKer.dddfEq6_99_of_DG' hKU)

/-- A sequence of scales along which LFPP converges almost surely, for every normalized field. -/
theorem exists_good_scales {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) :
    ∃ (εs : ℕ → ℝ) (hεs : ∀ k, 0 < εs k), Tendsto εs atTop (𝓝 0) ∧ T12Good γ εs hεs := by
  have he : Tendsto (fun k : ℕ => (1 : ℝ) / (k + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨φ, hφ, Ω, _, P, _, h, Dh, hh, hDm, hlen, hconv, -⟩ :=
    exists_subseq_coupling_ae' lem2_8_holds lem2_20_holds hγ hγ2 _ (fun k => by positivity) he
  have hεs : ∀ k, 0 < (1 : ℝ) / ((φ k : ℕ) + 1) := fun k => by positivity
  have h0 := he.comp hφ.tendsto_atTop
  exact ⟨_, hεs, h0, t12Good_of_coupling lem2_8_holds lem2_1GffApprox hγ hγ2 hh hεs h0 hlen hconv⟩

/-- **All continuous additions and all domains at once.** -/
theorem ae_locF_eq {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) {εs : ℕ → ℝ} {hεs : ∀ k, 0 < εs k}
    (hε0 : Tendsto εs atTop (𝓝 0)) (hG : T12Good γ εs hεs) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsNormalizedWPGFF h P) :
    ∀ᵐ ω ∂P, ∃ hD : (patchT (xiGamma γ) εs hεs (h ω)).IsLength, ∀ f : C(ℂ, ℝ),
      patchT (xiGamma γ) εs hεs (addFun (h ω) f) =
        weylMetric (xiGamma γ) f (patchT (xiGamma γ) εs hεs (h ω)) hD ∧
      ∀ (U : Opens ℂ) (z w : ℂ), locF (xiGamma γ) εs hεs U (addFun (h ω) f) z w =
        (patchT (xiGamma γ) εs hεs (addFun (h ω) f)).internal U z w := by
  filter_upwards [ae_truncLim_addFun_bdd (Dh := fun ω => patchT (xiGamma γ) εs hεs (h ω))
    lem2_1GffApprox (lem2_12 lem2_8_holds) hγ hγ2 hh hεs hε0 (hG P h hh).1 (hG P h hh).2]
    with ω ⟨hD, hB⟩
  refine ⟨hD, fun f => ⟨patchT_addFun_eq_weyl hε0 hD hB f, fun U z w => ?_⟩⟩
  rw [patchT_addFun_eq_weyl hε0 hD hB, L217.internal_eq_iInf_dyadicC _ U.isOpen]
  unfold locF
  exact iInf_congr fun W => iInf_congr fun _ => tChainInf_truncLim_addFun hε0 hD hB f W z w

/-! ### The constant between two normalizations -/

/-- The LFPP property of the metric with the normalization of Gwynne and Miller. -/
def LFPPLimit (γ : ℝ) (D : DistC → ContMetric) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → DistC), IsGFFPlusBddCont h P →
    TendstoInProbLU P
      (fun ε ω => (aEps (xiGamma γ) ε)⁻¹ • lfppDist (xiGamma γ) ε (h ω))
      (𝓝[>] 0) (fun ω => (D (h ω)).1)

theorem tendstoInMeasure_eval {D : DistC → ContMetric} {γ : ℝ} (hD : LFPPLimit γ D)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistC}
    (hh : IsNormalizedWPGFF h P) {εs : ℕ → ℝ} (hεs : ∀ k, 0 < εs k)
    (hε0 : Tendsto εs atTop (𝓝 0)) (p : ℂ × ℂ) :
    TendstoInMeasure P (fun n ω => (aEps (xiGamma γ) (εs n))⁻¹ * lfppDist (xiGamma γ) (εs n) (h ω) p)
      atTop (fun ω => (D (h ω)).1 p) := by
  have h1 := hD P h (isGFFPlusBddCont_of_normalizedWP hh)
  have hs : Tendsto εs atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hε0, Eventually.of_forall hεs⟩
  set R : ℝ := max ‖p.1‖ ‖p.2‖ + 1
  have hR : 0 < R := by positivity
  have hp : p ∈ Metric.closedBall (0 : ℂ) R ×ˢ Metric.closedBall (0 : ℂ) R := by
    constructor <;> rw [mem_closedBall_zero_iff]
    · exact (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
    · exact (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
  intro η hη
  by_cases htop : η = ⊤
  · subst htop
    refine tendsto_const_nhds.congr fun n => ?_
    symm
    rw [← measure_empty (μ := P)]
    congr 1
    ext ω
    simp [edist_ne_top]
  have h2 := (h1 R hR η.toReal (ENNReal.toReal_pos hη.ne' htop)).comp hs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => bot_le) fun n => ?_
  refine measure_mono fun ω hω => ?_
  change ENNReal.ofReal η.toReal ≤ _
  rw [ENNReal.ofReal_toReal htop]
  exact le_trans hω (le_iSup₂_of_le p hp le_rfl)

theorem dist_pos_of_ne (D : ContMetric) {x y : ℂ} (h : x ≠ y) : 0 < D.1 (x, y) := by
  have h0 : 0 ≤ D.1 (x, y) := dist_nonneg (x := D.pt x) (y := D.pt y)
  exact lt_of_le_of_ne h0 fun e => h (D.2.eq_of_eq_zero _ _ e.symm)

theorem exists_const {γ : ℝ} {D : DistC → ContMetric} (hD : LFPPLimit γ D)
    {εs : ℕ → ℝ} {hεs : ∀ k, 0 < εs k} (hε0 : Tendsto εs atTop (𝓝 0)) (hG : T12Good γ εs hεs)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistC}
    (hh : IsNormalizedWPGFF h P) :
    ∃ C : ℝ, 0 < C ∧ ∃ ns : ℕ → ℕ, StrictMono ns ∧
      Tendsto (fun n => (aEps (xiGamma γ) (εs (ns n)))⁻¹ / (aEpsDF (xiGamma γ) (εs (ns n)))⁻¹)
        atTop (𝓝 C) := by
  obtain ⟨ns, hns, hae⟩ := exists_subseq_ae_tendsto_all (ι := Unit) (E := fun _ => ℝ)
    (fun _ => tendstoInMeasure_eval hD hh hεs hε0 (0, 1))
  obtain ⟨ω, h1, h2⟩ := (hae.and (hG P h hh).2).exists
  have p1 := dist_pos_of_ne (D (h ω)) (zero_ne_one (α := ℂ))
  have p2 := dist_pos_of_ne (patchT (xiGamma γ) εs hεs (h ω)) (zero_ne_one (α := ℂ))
  have h3 := (((h2 1 one_pos).tendsto_at (x := ((0 : ℂ), (1 : ℂ))) (by simp)).comp hns.tendsto_atTop)
  refine ⟨_, div_pos p1 p2, ns, hns, ((h1 ()).div h3 p2.ne').congr' ?_⟩
  filter_upwards [h3.eventually (lt_mem_nhds p2)] with n hn
  simp only [Function.comp_apply] at hn ⊢
  have hl : lfppDist (xiGamma γ) (εs (ns n)) (h ω) (0, 1) ≠ 0 := by
    intro e; rw [e, mul_zero] at hn; exact lt_irrefl _ hn
  simp only [Pi.div_apply, Function.comp_apply]
  rw [mul_div_mul_right _ _ hl]

theorem ae_eq_const_mul {γ : ℝ} {D : DistC → ContMetric} (hD : LFPPLimit γ D)
    {εs : ℕ → ℝ} {hεs : ∀ k, 0 < εs k} (hG : T12Good γ εs hεs) (hε0 : Tendsto εs atTop (𝓝 0))
    {C : ℝ} {ns : ℕ → ℕ} (hns : StrictMono ns)
    (hC : Tendsto (fun n => (aEps (xiGamma γ) (εs (ns n)))⁻¹ / (aEpsDF (xiGamma γ) (εs (ns n)))⁻¹)
        atTop (𝓝 C))
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistC}
    (hh : IsNormalizedWPGFF h P) :
    ∀ᵐ ω ∂P, ∀ p : ℂ × ℂ, (D (h ω)).1 p = C * (patchT (xiGamma γ) εs hεs (h ω)).1 p := by
  obtain ⟨ms, hms, hae⟩ := exists_subseq_ae_tendsto_all (ι := ℕ) (E := fun _ => ℝ)
    (fun i => tendstoInMeasure_eval hD hh (fun k => hεs (ns k)) (hε0.comp hns.tendsto_atTop)
      (denseSeq (ℂ × ℂ) i))
  filter_upwards [hae, (hG P h hh).2] with ω h1 h2
  have key : ∀ i, (D (h ω)).1 (denseSeq (ℂ × ℂ) i) =
      C * (patchT (xiGamma γ) εs hεs (h ω)).1 (denseSeq (ℂ × ℂ) i) := by
    intro i
    set p := denseSeq (ℂ × ℂ) i
    by_cases hp : p.1 = p.2
    · have e : p = (p.1, p.1) := Prod.ext rfl hp.symm
      rw [e, (D (h ω)).2.self_eq_zero, (patchT (xiGamma γ) εs hεs (h ω)).2.self_eq_zero, mul_zero]
    have p2 := dist_pos_of_ne (patchT (xiGamma γ) εs hεs (h ω)) hp
    set R : ℝ := max ‖p.1‖ ‖p.2‖ + 1
    have hR : 0 < R := by positivity
    have hpR : p ∈ Metric.closedBall (0 : ℂ) R ×ˢ Metric.closedBall (0 : ℂ) R := by
      constructor <;> rw [mem_closedBall_zero_iff]
      · exact (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
      · exact (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
    have h3 := ((h2 R hR).tendsto_at hpR).comp (hns.comp hms).tendsto_atTop
    refine tendsto_nhds_unique (h1 i) (((hC.comp hms.tendsto_atTop).mul h3).congr' ?_)
    filter_upwards [h3.eventually (lt_mem_nhds p2)] with n hn
    simp only [Function.comp_apply] at hn ⊢
    have ha : (aEpsDF (xiGamma γ) (εs (ns (ms n))))⁻¹ ≠ 0 := by
      intro e; rw [e, zero_mul] at hn; exact lt_irrefl _ hn
    rw [← mul_assoc, div_mul_cancel₀ _ ha]
  have hcont : (fun p => (D (h ω)).1 p) = fun p => C * (patchT (xiGamma γ) εs hεs (h ω)).1 p :=
    (denseRange_denseSeq (ℂ × ℂ)).equalizer (D (h ω)).1.continuous
      (continuous_const.mul (patchT (xiGamma γ) εs hεs (h ω)).1.continuous) (funext key)
  exact congrFun hcont

/-! ### The universal functional -/

theorem contMetric_ext {D D' : ContMetric} (h : ∀ z w, D.1 (z, w) = D'.1 (z, w)) : D = D' :=
  Subtype.ext (ContinuousMap.ext fun p => h p.1 p.2)

theorem restrictTo_addFun (U : Opens ℂ) (h : DistC) (f : C(ℂ, ℝ)) :
    restrictTo U (addFun h f) = restrictTo U h + restrictTo U (ofCont f) := by
  ext φ; rfl

theorem exists_universal {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hS : IsStrongLQGMetric γ D) (hD : LFPPLimit γ D) :
    ∃ F : ∀ U : Opens ℂ, DistOn U → ℂ → ℂ → ℝ≥0∞, (∀ U, Measurable (F U)) ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistC),
        IsNormalizedWPGFF h P → ∀ᵐ ω ∂P, ∀ f : C(ℂ, ℝ),
          (D (addFun (h ω) f)).IsLength ∧ ∀ (U : Opens ℂ) (z w : ℂ),
            F U (restrictTo U (addFun (h ω) f)) z w = (D (addFun (h ω) f)).internal U z w := by
  obtain ⟨εs, hεs, hε0, hG⟩ := exists_good_scales hγ hγ2
  obtain ⟨Ω₀, _, P₀, _, h₀, hh₀⟩ := GFFExist.exists_normalizedWPGFF
  obtain ⟨C, hC0, ns, hns, hC⟩ := exists_const hD hε0 hG hh₀
  set ξ := xiGamma γ with hξ
  have hξ0 : 0 < ξ := DG.xiGamma_pos hγ
  set c : C(ℂ, ℝ) := ContinuousMap.const ℂ (Real.log C / ξ) with hc
  choose G hGm hGe using fun U : Opens ℂ => exists_locF_factor (ξ := ξ) (hεs := hεs) hε0 U
  refine ⟨fun U k => G U (k + restrictTo U (ofCont c)), fun U => (hGm U).comp ?_, ?_⟩
  · exact measurable_distOn_iff.2 fun φ => (measurable_distOn_apply φ).add_const _
  intro Ω _ P _ h hh
  filter_upwards [ae_locF_eq hγ hγ2 hε0 hG hh, ae_eq_const_mul hD hG hε0 hns hC hh,
    hS.weyl P h (isGFFPlusCont_of_wp' hh.1)] with ω ⟨hL, h1⟩ h2 h3 f
  have e0 : D (h ω) = weylMetric ξ c (patchT ξ εs hεs (h ω)) hL := by
    refine contMetric_ext fun z w => ?_
    have h4 := weylMetric_spec (ξ := ξ) (f := c) hL z w
    rw [hc, weylScale_const_of_isLength hL, mul_div_cancel₀ _ hξ0.ne', Real.exp_log hC0] at h4
    have n1 : 0 ≤ (weylMetric ξ c (patchT ξ εs hεs (h ω)) hL).1 (z, w) := contMetric_nonneg _ _
    have n2 : 0 ≤ C * (patchT ξ εs hεs (h ω)).1 (z, w) := mul_nonneg hC0.le (contMetric_nonneg _ _)
    rw [h2]
    exact ((ENNReal.ofReal_eq_ofReal_iff n1 n2).1 h4).symm
  have e1 : D (addFun (h ω) f) = patchT ξ εs hεs (addFun (h ω) (c + f)) := by
    refine contMetric_ext fun z w => ?_
    have h4 := h3 f z w
    rw [e0, weylScale_weylMetric, ← weylMetric_spec hL, ← (h1 (c + f)).1] at h4
    exact ((ENNReal.ofReal_eq_ofReal_iff (contMetric_nonneg _ _) (contMetric_nonneg _ _)).1 h4).symm
  refine ⟨by rw [e1, (h1 (c + f)).1]; exact weylMetric_isLength hL, fun U z w => ?_⟩
  have e2 : restrictTo U (addFun (h ω) f) + restrictTo U (ofCont c) =
      restrictTo U (addFun (h ω) (c + f)) := by
    rw [← restrictTo_addFun, addFun_addFun', add_comm]
  rw [e2, ← hGe, (h1 (c + f)).2, e1]

end CriticalFK.P124
