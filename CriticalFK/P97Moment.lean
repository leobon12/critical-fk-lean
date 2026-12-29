import CriticalFK.P97Rest

/-!
# P97: moments of the area of an interior disk for a free half-plane field

From the zero-boundary moment (Lemma 4.2, subcritical packet) by Hölder's inequality.  The loss in
the exponent is arbitrarily small, and the constant is uniform in the coupling.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.S03F1
open scoped ENNReal NNReal Classical

namespace CriticalFK.P97

theorem holder_split {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {D A : Ω → ℝ≥0∞}
    (hD : Measurable D) (hA : AEMeasurable A P) {s t : ℝ} (h : s.HolderConjugate t) (q : ℝ) :
    ∫⁻ ω, D ω ^ (1 / t) * A ω ^ q ∂P ≤
      (∫⁻ ω, D ω ∂P) ^ (1 / t) * (∫⁻ ω, A ω ^ (q * s) ∂P) ^ (1 / s) := by
  have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq P h.symm (f := fun ω => D ω ^ (1 / t))
    (g := fun ω => A ω ^ q) (hD.pow_const _).aemeasurable (hA.pow_const _)
  refine h1.trans (le_of_eq ?_)
  have ht : t ≠ 0 := h.symm.pos.ne'
  simp only [← ENNReal.rpow_mul, one_div_mul_cancel ht, ENNReal.rpow_one]

/-- The smooth rest changes the mass by at most the exponential of its supremum. -/
theorem mass_le {U : Window} {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {Z : Fld U} (H : Sk03.AreaGood γ Z)
    {u : ℂ → ℝ} (hu : ContinuousOn u (points U)) {A : Set ℂ} (hA : MeasurableSet A)
    {q : ℝ} (hq : 0 < q) {D : ℝ≥0∞}
    (hD : ∀ w ∈ A, ENNReal.ofReal (Real.exp (q * |u w|)) ≤ D) :
    S01.normalizedChaos γ (Z + regular U u) A ≤ D ^ (2 / q) * S01.normalizedChaos γ Z A := by
  have h1 := (S03A2M.area_add hγ H hu).2
  have h2 : ∀ w ∈ A, ENNReal.ofReal (Real.exp (γ * u w)) ≤ D ^ (2 / q) := fun w hw => by
    calc ENNReal.ofReal (Real.exp (γ * u w)) ≤ ENNReal.ofReal (Real.exp (q * |u w|) ^ (2 / q)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← Real.exp_mul]
          refine Real.exp_le_exp.2 ?_
          rw [show q * |u w| * (2 / q) = 2 * |u w| by field_simp]
          have := le_abs_self (u w)
          have := abs_nonneg (u w)
          nlinarith [hγ.1, hγ.2]
      _ = ENNReal.ofReal (Real.exp (q * |u w|)) ^ (2 / q) :=
          (ENNReal.ofReal_rpow_of_pos (Real.exp_pos _)).symm
      _ ≤ _ := ENNReal.rpow_le_rpow (hD w hw) (by positivity)
  simp only [S01.normalizedChaos, Measure.smul_apply, smul_eq_mul, h1]
  rw [withDensity_apply _ hA, mul_left_comm]
  gcongr
  refine (setLIntegral_mono' hA h2).trans ?_
  rw [setLIntegral_const]

/-- **Moments of interior disks**, uniformly in the coupling. -/
theorem ball_moment (h42 : S04.L4_2_subcritical) {z : ℂ} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hle : ballW z R ≤ hWin) :
    ∃ p γ₀ : ℝ, p ∈ Ioo (1 / 2 : ℝ) 1 ∧ S04.Subcritical γ₀ ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {G : Ω → HField} {K : ℂ → ℂ → ℝ},
        Ker hWin K → Measurable G → IsGauss hWin K P G → IsFree hWin kerH P G →
        ∀ p' ∈ Ioo 0 p, ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ γ ∈ Ioo γ₀ 2,
          ∫⁻ ω, (S01.normalizedChaos γ (G ω) (Metric.closedBall z r)) ^ p' ∂P ≤ C := by
  obtain ⟨p, γ₀, hp, hγ₀, C, hC, hmom⟩ := h42 z r R hr hrR
  refine ⟨p, γ₀, hp, hγ₀, fun {Ω _ P G K} hK hm hG hF p' hp' => ?_⟩
  have hP := hG.prob
  have hp0 : 0 < p := hp'.1.trans hp'.2
  obtain ⟨Z, u, hZ, hu, hs⟩ : ∃ (Z : Ω → Fld (ballW z R)) (u : Ω → ℂ → ℝ),
      LQGMetric.IsZeroBoundaryGFF (ballW z R) Z P ∧
      (∀ ω, ∃ g, ∃ c : ℝ, (InnerProductSpace.HarmonicOnNhd g (Metric.ball z R) ∨
        g = fun _ => 0) ∧ u ω = fun z => g z + c) ∧
      ∀ᵐ ω ∂P, restrictField (ballW z R) (G ω) = Z ω + regular (ballW z R) (u ω) :=
    S03S2.split_cell .half hF (.disk z R) hle hle
  have huh : ∀ ω, InnerProductSpace.HarmonicOnNhd (u ω) (Metric.ball z R) := fun ω => by
    obtain ⟨g, c, hg, he⟩ := hu ω
    rw [he]
    have hc := InnerProductSpace.harmonicOnNhd_const (s := Metric.ball z R) c
    rcases hg with hg | hg
    · exact InnerProductSpace.HarmonicOnNhd.add hg hc
    · rw [hg]
      simp
  have huc : ∀ ω, ContinuousOn (u ω) (points (ballW z R)) := fun ω y hy =>
    (huh ω y hy).1.continuousAt.continuousWithinAt
  have hst : (p / p').HolderConjugate (p / p').conjExponent :=
    Real.HolderConjugate.conjExponent ((one_lt_div hp'.1).2 hp'.2)
  set s := p / p' with hs'
  set t := s.conjExponent
  have ht : 0 < t := hst.symm.pos
  have hq : 0 < 2 * p' * t := by have := hp'.1; positivity
  obtain ⟨D, hDm, hDf, hD⟩ := rest_sup hK hm hG hr hrR hle hZ huh hs (2 * p' * t)
  refine ⟨(∫⁻ ω, D ω ∂P) ^ (1 / t) * C ^ (1 / s), ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) hDf)
    (ENNReal.rpow_lt_top_of_nonneg (by have := hst.pos; positivity) hC.ne), fun γ hγ => ?_⟩
  have hγ0 : γ ∈ Ioo (0 : ℝ) 2 :=
    ⟨((Real.sqrt_nonneg _).trans_lt hγ₀.1).trans hγ.1, hγ.2⟩
  have hgZ : GFF P Z fun _ => 0 := S03S2.gff_iff_zb.2 ⟨hP, hZ⟩
  have g1 : ∀ᵐ ω ∂P, Sk03.AreaGood γ (Z ω) :=
    ae_of_ae_map hZ.measurable.aemeasurable (S03A9A.area_good hγ0 (S03A9A.loc_gff hgZ))
  have g2 : ∀ᵐ ω ∂P, Sk03.AreaGood γ (G ω) :=
    ae_of_ae_map hm.aemeasurable (S03A9A.area_good hγ0 (S03S2.loc_free .half hF))
  have hin : Metric.closedBall z r ⊆ points (ballW z R) := Metric.closedBall_subset_ball hrR
  have hle1 : ∀ᵐ ω ∂P, (S01.normalizedChaos γ (G ω) (Metric.closedBall z r)) ^ p' ≤
      D ω ^ (1 / t) * (S01.normalizedChaos γ (Z ω) (Metric.closedBall z r)) ^ p' := by
    filter_upwards [g1, g2, hs, hD] with ω a1 a2 a3 a4
    have e : S01.normalizedChaos γ (G ω) (Metric.closedBall z r) =
        S01.normalizedChaos γ (restrictField (ballW z R) (G ω)) (Metric.closedBall z r) := by
      simp only [S01.normalizedChaos, Measure.smul_apply, (S03A4.area_restrict hle a2.lim).2]
      rw [Measure.restrict_apply measurableSet_closedBall, inter_eq_left.2 hin]
    rw [e, a3]
    refine (ENNReal.rpow_le_rpow (mass_le hγ0 a1 (huc ω) measurableSet_closedBall hq a4)
      hp'.1.le).trans (le_of_eq ?_)
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp'.1.le, ← ENNReal.rpow_mul]
    congr 2
    have := hp'.1.ne'
    field_simp
  have hAm : Measurable fun T : Fld (ballW z R) =>
      S01.normalizedChaos γ T (Metric.closedBall z r) :=
    (Measure.measurable_coe measurableSet_closedBall).comp (P53.measurable_normalizedChaos γ _)
  refine (lintegral_mono_ae hle1).trans
    ((holder_split hDm (hAm.comp hZ.measurable).aemeasurable hst p').trans ?_)
  gcongr
  · have := hst.pos; positivity
  have e1 : p' * s = p := by rw [hs']; have := hp'.1.ne'; field_simp
  have e2 := Lib.N25_2.map_eq_gffLaw_zero
    (LQGMetric.zbAdmissible_of_isBounded (Metric.isBounded_ball (x := z) (r := R))) hZ
  rw [e1]
  have e3 : ∫⁻ ω, (S01.normalizedChaos γ (Z ω) (Metric.closedBall z r)) ^ p ∂P =
      ∫⁻ T, (S01.normalizedChaos γ T (Metric.closedBall z r)) ^ p
        ∂gffLaw (ballW z R) (fun _ => 0) := by
    rw [← show P.map Z = gffLaw (ballW z R) (fun _ => 0) from e2,
      lintegral_map (hAm.pow_const p) hZ.measurable]
  refine (le_of_eq e3).trans (le_trans (le_of_eq ?_) (hmom γ hγ))
  refine lintegral_congr fun T => ?_
  simp only [S01.normalizedChaos, Measure.smul_apply, smul_eq_mul, S04.gap,
    ENNReal.div_eq_inv_mul]

end CriticalFK.P97
