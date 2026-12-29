import CriticalFK.P53Selector
import CriticalFK.S04Statements3
import MoT.S03A9A
import MoT.S03S2F

/-!
# P97: exponential moments of the smooth rest of a free field in a disk

A free field `G` with Gaussian pairings is, in a disk, a zero boundary field plus a harmonic
function plus a constant.  The sum of the last two has all exponential moments on compact subsets.
No independence of the two parts is used, only Gaussian pairings with bumps.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.S03F1
open InteractingSLE.GFF (IsHarmRep restrictDist bumpTest bumpMass bumpMass_pos bumpFun)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P97

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

theorem lint_exp {X : Ω → ℝ} (hX : Measurable X) {v : ℝ} (hv : 0 ≤ v)
    (h : P.map X = gaussianReal 0 v.toNNReal) (t : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (t * X ω)) ∂P = ENNReal.ofReal (Real.exp (t ^ 2 * v / 2)) := by
  have h1 : ∫⁻ ω, ENNReal.ofReal (Real.exp (t * X ω)) ∂P =
      ∫⁻ y, ENNReal.ofReal (Real.exp (t * y)) ∂gaussianReal 0 v.toNNReal := by
    rw [← h, lintegral_map (by fun_prop) hX]
  have h2 : Integrable (fun y : ℝ => Real.exp (t * y)) (gaussianReal 0 v.toNNReal) :=
    integrable_exp_mul_gaussianReal (μ := 0) (v := v.toNNReal) t
  have h3 := congrFun (mgf_id_gaussianReal (μ := 0) (v := v.toNNReal)) t
  simp only [mgf, id, zero_mul, zero_add, Real.coe_toNNReal _ hv] at h3
  rw [h1, ← ofReal_integral_eq_lintegral_ofReal h2 (Eventually.of_forall fun _ =>
    (Real.exp_pos _).le), h3, mul_comm v]

theorem exp_sub_le (a b : ℝ) :
    ENNReal.ofReal (Real.exp (a - b)) ≤
      ENNReal.ofReal (Real.exp (2 * a)) + ENNReal.ofReal (Real.exp (-2 * b)) := by
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases le_total (a - b) (2 * a) with h | h
  · exact (Real.exp_le_exp.2 h).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
  · exact (Real.exp_le_exp.2 (by linarith)).trans (le_add_of_nonneg_left (Real.exp_pos _).le)

/-- Variances of pairings with tests supported in a compact disk are uniformly bounded. -/
theorem pair_bound {U : Window} {K : ℂ → ℂ → ℝ} (hK : Ker U K) {z : ℂ} {s S : ℝ} (hs : 0 < s)
    (hsS : s < S) (hU : Metric.closedBall z S ⊆ points U) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ (ρ : Test U), (∀ w, 0 ≤ ρ w ∧ ρ w ≤ 1) →
      (∀ w ∉ Metric.closedBall z s, ρ w = 0) → pair K ρ ρ ≤ V := by
  let b : ContDiffBump z := ⟨s, S, hs, hsS⟩
  let Φ : Test U := ⟨b, b.contDiff, b.hasCompactSupport, by
    rw [b.tsupport_eq]; exact hU⟩
  have hΦ : ∀ w, 0 ≤ Φ w := fun w => b.nonneg
  have hΦ1 : ∀ w ∈ Metric.closedBall z s, Φ w = 1 := fun w hw => b.one_of_mem_closedBall hw
  refine ⟨∫ p : ℂ × ℂ, ‖K p.1 p.2 * Φ p.1 * Φ p.2‖ ∂(volume.prod volume),
    integral_nonneg fun _ => norm_nonneg _, fun ρ h01 h0 => ?_⟩
  have hle : ∀ w, ρ w ≤ Φ w := fun w => by
    by_cases hw : w ∈ Metric.closedBall z s
    · rw [hΦ1 w hw]; exact (h01 w).2
    · rw [h0 w hw]; exact hΦ w
  rw [pair_prod hK]
  refine integral_mono (hK.int ρ ρ) (hK.int Φ Φ).norm fun p => ?_
  refine (le_abs_self _).trans ?_
  simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h01 _).1, abs_of_nonneg (hΦ _)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hle _) (abs_nonneg _)) (hle _) (h01 _).1
    (mul_nonneg (abs_nonneg _) (hΦ _))

/-- The scaled bump, of values at most one. -/
theorem bump01 (y : ℂ) (δ : ℝ) (w : ℂ) : 0 ≤ bumpFun y δ w ∧ bumpFun y δ w ≤ 1 :=
  ⟨InteractingSLE.GFF.bumpFun_nonneg _ _ _, (InteractingSLE.GFF.bumpFun_le _ _ _).trans (by
    rw [expNegInvGlue, ite_eq_right (by norm_num)]
    exact Real.exp_le_one_iff.2 (by norm_num))⟩

/-- **Exponential moments of the rest.** -/
theorem rest_sup {K : ℂ → ℂ → ℝ} (hK : Ker hWin K) {G : Ω → HField} (hm : Measurable G)
    (hG : IsGauss hWin K P G) {z : ℂ} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hle : ballW z R ≤ hWin) {Z : Ω → Fld (ballW z R)}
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
      let ρ' : Test hWin := asTest hWin ρ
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

end CriticalFK.P97
