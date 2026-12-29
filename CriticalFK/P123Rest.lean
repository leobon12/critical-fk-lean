import CriticalFK.P97Rest

/-!
# P123: exponential moments of the smooth rest of a free field in a disk, on any domain
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.S03F1
open InteractingSLE.GFF (IsHarmRep restrictDist bumpTest bumpMass bumpMass_pos bumpFun)
open CriticalFK.P97 (pair_bound lint_exp exp_sub_le bump01)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P123

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Exponential moments of the rest**, for a Gaussian field on any domain (the proof of
`CriticalFK.P97.rest_sup`, which is stated for the half-plane only). -/
theorem rest_sup {U : Window} {K : ℂ → ℂ → ℝ} (hK : Ker U K) {G : Ω → Fld U} (hm : Measurable G)
    (hG : IsGauss U K P G) {z : ℂ} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hle : ballW z R ≤ U) {Z : Ω → Fld (ballW z R)}
    (hZ : LQGMetric.IsZeroBoundaryGFF (ballW z R) Z P) {u : Ω → ℂ → ℝ}
    (hu : ∀ ω, InnerProductSpace.HarmonicOnNhd (u ω) (Metric.ball z R))
    (hs : ∀ᵐ ω ∂P, restrictField (ballW z R) (G ω) = Z ω + regular (ballW z R) (u ω)) (q : ℝ) :
    ∃ D : Ω → ℝ≥0∞, Measurable D ∧ ∫⁻ ω, D ω ∂P ≠ ⊤ ∧
      ∀ᵐ ω ∂P, ∀ w ∈ Metric.closedBall z r,
        ENNReal.ofReal (Real.exp (q * |u ω w|)) ≤ D ω := by
  have hP := hG.prob
  let B : Window := ballW z R
  set δ := (R - r) / 4 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  set K' := Metric.closedBall z (r + δ) with hK'
  have hK'm : MeasurableSet K' := Metric.isClosed_closedBall.measurableSet
  have hK'c : IsCompact K' := isCompact_closedBall _ _
  have hBb : Bornology.IsBounded (B : Set ℂ) := Metric.isBounded_ball
  have hb : ∀ y ∈ K', Metric.closedBall y δ ⊆ Metric.closedBall z (r + 2 * δ) := fun y hy =>
    Metric.closedBall_subset_closedBall' (by rw [hK', Metric.mem_closedBall] at hy; linarith)
  have hin : Metric.closedBall z (r + 3 * δ) ⊆ (B : Set ℂ) :=
    Metric.closedBall_subset_ball (by rw [hδ]; linarith)
  have hbB : ∀ y ∈ K', Metric.closedBall y δ ⊆ (B : Set ℂ) := fun y hy =>
    ((hb y hy).trans (Metric.closedBall_subset_closedBall (by linarith))).trans hin
  have hwK : ∀ w ∈ Metric.closedBall z r, Metric.closedBall w δ ⊆ K' := fun w hw =>
    Metric.closedBall_subset_closedBall' (by rw [Metric.mem_closedBall] at hw; linarith)
  have hKB : K' ⊆ (B : Set ℂ) :=
    (Metric.closedBall_subset_closedBall (by linarith)).trans hin
  have hrm : Measurable fun ω => restrictField B (G ω) :=
    (Lib.N2_3R.measurable_restrictField hle).comp hm
  let Y : Ω → Fld B := fun ω => restrictField B (G ω) - Z ω
  have hYa : ∀ ω φ, Y ω φ = restrictField B (G ω) φ - Z ω φ := fun _ _ => rfl
  have hYm : Measurable Y := LQGMetric.measurable_distOn_iff.2 fun φ =>
    ((LQGMetric.measurable_distOn_apply φ).comp hrm).sub
      ((LQGMetric.measurable_distOn_apply φ).comp hZ.measurable)
  have hself : ∀ T : Fld B, restrictDist B T = T := fun T => by
    refine ContinuousLinearMap.ext fun φ => ?_
    exact congrArg T (DFunLike.coe_injective (LQGMetric.GM.coe_testIncl le_rfl φ))
  have hrep : ∀ᵐ ω ∂P, IsHarmRep B (restrictDist B (Y ω)) (u ω) := by
    filter_upwards [hs] with ω hω
    refine ⟨hu ω, fun φ => ?_⟩
    have hc : ContinuousOn (u ω) (points B) :=
      fun y hy => (hu ω y hy).1.continuousAt.continuousWithinAt
    rw [hself, hYa, hω, S03S2.add_app, S03S2.reg_apply (S03S2.loc_cont hc), add_sub_cancel_left]
  obtain ⟨S, g, hS, hS0, hgm, hSr, hg⟩ := InteractingSLE.GFF.exists_measurable_harmonic_version
    (le_refl B) hYm (hrep.mono fun ω h => ⟨_, h⟩)
  have hSae : ∀ᵐ ω ∂P, ω ∈ S := ae_iff.2 hS0
  set m : ℝ := δ ^ 2 * bumpMass with hmd
  have hm0 : 0 < m := mul_pos (by positivity) bumpMass_pos
  let E : ℝ → Ω → ℝ≥0∞ := fun t ω => ∫⁻ y in K', ENNReal.ofReal (Real.exp (t * g (ω, y)))
  have hEj : ∀ t : ℝ, Measurable fun p : Ω × ℂ => ENNReal.ofReal (Real.exp (t * g p)) :=
    fun t => by fun_prop
  have hEm : ∀ t, Measurable (E t) := fun t => (hEj t).lintegral_prod_right'
  obtain ⟨V, hV0, hV⟩ := pair_bound hK (z := z) (s := r + 2 * δ) (S := r + 3 * δ)
    (by linarith) (by linarith) (hin.trans hle)
  obtain ⟨C, hC0, hC⟩ := S03A3.var_le hBb
  set b : ℝ := δ ^ (1 / 4 : ℝ) with hbd
  have hb0 : 0 < b := Real.rpow_pos_of_pos hδ0 _
  have hb4 : b ^ 4 = δ := by
    rw [hbd, ← Real.rpow_natCast, ← Real.rpow_mul hδ0.le]; norm_num
  have hEf : ∀ t, ∫⁻ ω, E t ω ∂P ≠ ⊤ := by
    intro t
    have hpt : ∀ y ∈ K', ∫⁻ ω, ENNReal.ofReal (Real.exp (t * g (ω, y))) ∂P ≤
        ENNReal.ofReal (Real.exp ((2 * (t / m)) ^ 2 * V / 2)) +
          ENNReal.ofReal (Real.exp ((-2 * (t / m)) ^ 2 * (C * 1 ^ 2 * b ^ 15) / 2)) := by
      intro y hy
      let ρ : Test B := bumpTest y hδ0 (hbB y hy)
      let ρ' : Test U := asTest U ρ
      have hρ' : ∀ w, ρ' w = bumpFun y δ w := fun w => asTest_apply hle ρ w
      have h1 : ∀ᵐ ω ∂P, ENNReal.ofReal (Real.exp (t * g (ω, y))) ≤
          ENNReal.ofReal (Real.exp (2 * (t / m) * G ω ρ')) +
            ENNReal.ofReal (Real.exp (-2 * (t / m) * Z ω ρ)) := by
        filter_upwards [hSae] with ω hω
        obtain ⟨v, hv⟩ := hSr _ hω
        have h2 : Y ω ρ = v y * m :=
          InteractingSLE.GFF.apply_bumpTest_of_isHarmRep le_rfl hv hδ0 (hbB y hy)
        have h3 : t * g (ω, y) = t / m * G ω ρ' - t / m * Z ω ρ := by
          rw [hg _ hω v hv y (hKB hy), ← mul_sub, ← restrict_eval hle, ← hYa, h2]
          field_simp
        rw [h3]
        refine (exp_sub_le _ _).trans (le_of_eq ?_)
        rw [mul_assoc 2, show -2 * (t / m * Z ω ρ) = -2 * (t / m) * Z ω ρ by ring]
      refine (lintegral_mono_ae h1).trans ?_
      have m1 : Measurable fun ω => G ω ρ' := (S03F1.measurable_eval ρ').comp hm
      have m2 : Measurable fun ω => Z ω ρ := (S03F1.measurable_eval ρ).comp hZ.measurable
      rw [lintegral_add_left (by fun_prop)]
      have l1 := (isGauss_iff_gau.1 hG).law hK (Submodule.mem_top (x := ρ'))
      have l2 := hZ.process.gaussian.hasGaussianLaw_eval ρ
      have l3 := l2.map_eq_gaussianReal
      rw [hZ.process.centered] at l3
      have l4 : Var[fun ω => Z ω ρ; P] = QuantumZipper.zeroGFFTestCov (B : Set ℂ) ρ ρ := by
        rw [← covariance_self l2.aemeasurable]; exact hZ.process.covariance_eq ρ ρ
      rw [lint_exp m1 l1.1 l1.2, lint_exp m2 (variance_nonneg _ _) l3]
      have b1 : pair K ρ' ρ' ≤ V := hV ρ' (fun w => by rw [hρ']; exact bump01 _ _ _) fun w hw => by
        rw [hρ']
        refine InteractingSLE.GFF.bumpFun_eq_zero hδ0 ?_
        by_contra hlt
        exact hw (hb y hy (Metric.mem_closedBall.2 (not_le.1 hlt).le))
      have b2 : Var[fun ω => Z ω ρ; P] ≤ C * 1 ^ 2 * b ^ 15 := by
        rw [l4]
        refine hC ρ y b 1 hb0 zero_le_one (fun x => ?_) fun x hx => ?_
        · change |bumpFun y δ x| ≤ 1
          rw [abs_of_nonneg (bump01 y δ x).1]; exact (bump01 y δ x).2
        · exact InteractingSLE.GFF.bumpFun_eq_zero hδ0
            (by rw [hb4] at hx; rw [dist_eq_norm]; exact hx.le)
      gcongr
    have h6 : ∫⁻ ω, E t ω ∂P = ∫⁻ y in K', ∫⁻ ω, ENNReal.ofReal (Real.exp (t * g (ω, y))) ∂P :=
      lintegral_lintegral_swap (hEj t).aemeasurable
    rw [h6]
    refine ne_top_of_le_ne_top ?_ (setLIntegral_mono' hK'm hpt)
    rw [setLIntegral_const]
    exact ENNReal.mul_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩)
      hK'c.measure_lt_top.ne
  set c : ℝ≥0∞ := ENNReal.ofReal (expNegInvGlue 1) / ENNReal.ofReal m with hc
  have hm1 : ENNReal.ofReal m ≠ 0 := (ENNReal.ofReal_pos.2 hm0).ne'
  have hct : c ≠ ⊤ := ENNReal.div_ne_top ENNReal.ofReal_ne_top hm1
  refine ⟨fun ω => c * (E q ω + E (-q) ω), (((hEm q).add (hEm (-q))).const_mul c), ?_, ?_⟩
  · have a3 : Measurable fun ω => E q ω + E (-q) ω := (hEm q).add (hEm (-q))
    show ∫⁻ ω, c * (E q ω + E (-q) ω) ∂P ≠ ⊤
    rw [lintegral_const_mul _ a3, lintegral_add_left (hEm q)]
    exact ENNReal.mul_ne_top hct (ENNReal.add_ne_top.2 ⟨hEf q, hEf (-q)⟩)
  · filter_upwards [hSae, hrep] with ω hω hrω w hw
    have key : ∀ t : ℝ, ENNReal.ofReal (Real.exp (t * u ω w)) ≤ c * E t ω := fun t => by
      have h1 := InteractingSLE.GFF.ofReal_exp_mul_le_lintegral_of_harmonic B.isOpen (hu ω)
        hδ0 ((hwK w hw).trans hKB) t (hwK w hw)
      have h2 : ∫⁻ y in K', ENNReal.ofReal (Real.exp (t * u ω y)) = E t ω :=
        setLIntegral_congr_fun hK'm fun y hy => by simp only [hg _ hω _ hrω y (hKB hy)]
      rw [h2, ENNReal.ofReal_mul (Real.exp_pos _).le] at h1
      rw [hc, ENNReal.mul_comm_div, mul_div_assoc',
        ENNReal.le_div_iff_mul_le (Or.inl hm1) (Or.inl ENNReal.ofReal_ne_top)]
      exact h1
    rcases abs_choice (u ω w) with h1 | h1
    · rw [h1]; exact (key q).trans (by gcongr; exact le_self_add)
    · rw [h1, show q * -u ω w = -q * u ω w by ring]
      exact (key (-q)).trans (by gcongr; exact le_add_self)

end CriticalFK.P123
