import GaussianLQG.LQG.Bridge.RotMetric
import CriticalFK.P126CovB

/-! The metric of the reflected whole-plane field: `D (h ∘ conj) (z, w) = D h (conj z, conj w)`, and
the same for the reflection `z ↦ conj z + π i`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LQGMetric LQGMetric.DFGPS LQGMetric.GFFInv GaussianLQG
open scoped ENNReal
namespace CriticalFK.P129
open CriticalFK.S06 CriticalFK.P126

/-- `φ ↦ φ ∘ conj`. -/
def cjT : TestC →L[ℝ] TestC := testCLEPull Complex.conjCLE
def cjD (h : DistC) : DistC := h.comp cjT

theorem cjT_apply (φ : TestC) (x : ℂ) : cjT φ x = φ (star x) := rfl
theorem cjD_apply (h : DistC) (φ : TestC) : cjD h φ = h (cjT φ) := rfl

theorem norm_star' (x : ℂ) : ‖star x‖ = ‖x‖ := norm_star x

theorem integral_cj (F : ℂ → ℝ) : ∫ x, F (star x) = ∫ x, F x :=
  (Complex.conjLIE.measurePreserving).integral_comp Complex.conjLIE.toHomeomorph.measurableEmbedding F

theorem logCov_cj (φ ψ : ℂ → ℝ) : logCov (fun x => φ (star x)) (fun y => ψ (star y)) = logCov φ ψ := by
  unfold logCov
  rw [← integral_cj]
  congr 1; funext x
  rw [← integral_cj]
  congr 1; funext y
  beta_reduce
  rw [star_star, star_star, ← star_sub, norm_star']

def cj0 (φ : TestC0) : TestC0 := ⟨cjT φ.1, by
  have := integral_cj fun x => φ.1 x
  exact this.trans φ.2⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistC}

theorem wp_cj (hh : IsWholePlaneGFF h P) : IsWholePlaneGFF (fun ω => cjD (h ω)) P where
  measurable := measurable_distC_iff.2 fun φ => (measurable_pair (cjT φ)).comp hh.measurable
  gaussian := hh.gaussian.comp_right cj0
  centered φ := hh.centered (cj0 φ)
  covariance_eq φ ψ := (hh.covariance_eq (cj0 φ) (cj0 ψ)).trans (logCov_cj _ _)

/-! ### The mollified field -/

theorem heatKernel_cj (s : ℝ) (z x : ℂ) : heatKernel s z (star x) = heatKernel s (star z) x := by
  unfold heatKernel
  rw [← norm_star' (z - star x), star_sub, star_star]

def cjDiff (s : ℝ) (z : ℂ) (n : ℕ) : TestC := cjT (heatTrunc s z n) - heatTrunc s (star z) n

theorem cjDiff_apply (s : ℝ) (z : ℂ) (n : ℕ) (x : ℂ) : cjDiff s z n x = heatKernel s (star z) x *
    ((cutoff n : ℂ → ℝ) (star x) - (cutoff n : ℂ → ℝ) x) := by
  show cjT (heatTrunc s z n) x - heatTrunc s (star z) n x = _
  rw [cjT_apply, heatTrunc_apply, heatTrunc_apply, heatKernel_cj]
  ring

theorem abs_cjDiff_le {s : ℝ} (hs : 0 < s) (z : ℂ) (n : ℕ) (x : ℂ) :
    |cjDiff s z n x| ≤ (2 * Real.pi * s)⁻¹ * Real.exp (s / 2 + ‖z‖) * Real.exp (-(n : ℝ)) := by
  rw [cjDiff_apply]
  have hnx := norm_star' x
  by_cases hx : ‖x‖ ≤ (n : ℝ) + 1
  · rw [cutoff_eq_one (hnx ▸ hx), cutoff_eq_one hx, sub_self, mul_zero, abs_zero]
    positivity
  push Not at hx
  have hp := heatKernel_nonneg s hs.le (star z) x
  have hc : |(cutoff n : ℂ → ℝ) (star x) - (cutoff n : ℂ → ℝ) x| ≤ 1 := by
    have := (cutoff n).nonneg (x := star x); have := (cutoff n).le_one (x := star x)
    have := (cutoff n).nonneg (x := x); have := (cutoff n).le_one (x := x)
    rw [abs_le]; constructor <;> linarith
  rw [abs_mul, abs_of_nonneg hp]
  refine (mul_le_of_le_one_right hp hc).trans ?_
  unfold heatKernel
  rw [mul_assoc _ (Real.exp _)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity : (0 : ℝ) ≤ (2 * Real.pi * s)⁻¹)
  refine (exp_neg_sq_div_le' s _ 1 hs one_pos).trans ?_
  rw [← Real.exp_add]
  apply Real.exp_le_exp.2
  have ht : ‖x‖ - ‖z‖ ≤ ‖star z - x‖ := by
    have := norm_sub_norm_le x (star z)
    rw [norm_sub_rev, norm_star'] at this
    linarith
  simp only [one_pow, mul_one, div_one]
  linarith

theorem cjDiff_eq_zero (s : ℝ) (z : ℂ) (n : ℕ) (x : ℂ) (hx : (n : ℝ) + 3 ≤ ‖x‖) : cjDiff s z n x = 0 := by
  rw [cjDiff_apply, cutoff_eq_zero (by rw [norm_star']; linarith), cutoff_eq_zero (by linarith), sub_self, mul_zero]

theorem mollify_cj_at (hh : IsWholePlaneGFF h P) {ε : ℝ} (hε : ε ≠ 0) (z : ℂ) :
    ∀ᵐ ω ∂P, heatMollify ε (cjD (h ω)) z = heatMollify ε (h ω) (star z) := by
  have hs : 0 < ε ^ 2 / 2 := by positivity
  have h1 := hh.ae_tendsto_heatMollify ε hε (star z)
  have h3 := hh.ae_summable_abs_of_decay (fun n => cjDiff (ε ^ 2 / 2) z n)
    (by positivity) (fun n w => abs_cjDiff_le hs z n w) (fun n w hw => cjDiff_eq_zero _ z n w hw)
  filter_upwards [h1, h3] with ω h1 h3
  have h4 := h1.add h3.of_abs.tendsto_atTop_zero
  rw [add_zero] at h4
  refine Tendsto.limUnder_eq (h4.congr fun n => ?_)
  rw [cjD_apply, cjDiff, map_sub]; ring

theorem mollify_cj (hh : IsWholePlaneGFF h P) {ε : ℝ} (hε : ε ≠ 0) :
    ∀ᵐ ω ∂P, ∀ z, heatMollify ε (cjD (h ω)) z = heatMollify ε (h ω) (star z) := by
  obtain ⟨S, hSc, hSd⟩ := TopologicalSpace.exists_countable_dense ℂ
  have hall := (ae_ball_iff hSc).2 fun z _ => mollify_cj_at hh hε z
  have hc1 := (wp_cj hh).ae_tendstoLocallyUniformly_heatMollify ε hε
  have hc2 := hh.ae_tendstoLocallyUniformly_heatMollify ε hε
  filter_upwards [hall, hc1, hc2] with ω hω h1 h2
  have := Continuous.ext_on hSd h1.2 (h2.2.comp continuous_star) fun z hz => hω z hz
  exact fun z => congrFun this z

/-! ### Paths -/

theorem path_cj {p : ℝ → ℂ} {z w : ℂ} (hp : IsPiecewiseC1Path p z w) :
    IsPiecewiseC1Path (fun t => star (p t)) (star z) (star w) := by
  obtain ⟨k, t, ht, h0, h1, hC⟩ := hp.piecewise
  exact ⟨by simp [hp.source], by simp [hp.target], hp.continuousOn.star, k, t, ht, h0, h1, fun i =>
    Complex.conjCLE.contDiff.comp_contDiffOn (hC i)⟩

theorem len_cj (ξ : ℝ) (φ : ℂ → ℝ) (p : ℝ → ℂ) :
    lfppLen ξ φ (fun t => star (p t)) = lfppLen ξ (fun x => φ (star x)) p := by
  unfold lfppLen
  refine lintegral_congr fun t => ?_
  have : deriv (fun t => star (p t)) t = star (deriv p t) := deriv.star
  rw [this, norm_star']

theorem dist_cj {ξ ε : ℝ} {k : DistC} (H : ∀ x, heatMollify ε (cjD k) x = heatMollify ε k (star x)) (z w : ℂ) :
    lfppDistE ξ ε (cjD k) z w = lfppDistE ξ ε k (star z) (star w) := by
  have e : heatMollify ε (cjD k) = fun x => heatMollify ε k (star x) := funext H
  unfold lfppDistE
  rw [e]
  refine le_antisymm (le_iInf fun p => ?_) (le_iInf fun p => ?_)
  · have hp := path_cj p.2
    rw [star_star, star_star] at hp
    refine iInf_le_of_le ⟨_, hp⟩ (le_of_eq ?_)
    rw [← len_cj]; simp only [star_star]
  · refine iInf_le_of_le ⟨_, path_cj p.2⟩ (le_of_eq (len_cj _ _ _))

/-- **The metric of the reflected field.** -/
theorem metric_cj {γ : ℝ} {D : DistC → ContMetric}
    (hD : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistC), IsGFFPlusBddCont h P →
      TendstoInProbLU P (fun ε ω => (aEps (xiGamma γ) ε)⁻¹ • lfppDist (xiGamma γ) ε (h ω)) (𝓝[>] 0) (fun ω => (D (h ω)).1))
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsWholePlaneGFF h P) :
    ∀ᵐ ω ∂P, ∀ u v : ℂ, (D (cjD (h ω))).1 (u, v) = (D (h ω)).1 (star u, star v) := by
  have hX := hD P h (isGFFPlusBddCont_of_isWholePlaneGFF hh)
  have hX' := hD P (fun ω => cjD (h ω)) (isGFFPlusBddCont_of_isWholePlaneGFF (wp_cj hh))
  have hXX' : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ ω ∂P, ∀ p : ℂ × ℂ,
      ((aEps (xiGamma γ) ε)⁻¹ • lfppDist (xiGamma γ) ε (cjD (h ω))) p =
        ((aEps (xiGamma γ) ε)⁻¹ • lfppDist (xiGamma γ) ε (h ω)) (star p.1, star p.2) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    filter_upwards [mollify_cj hh (ne_of_gt hε)] with ω hω p
    simp only [Pi.smul_apply, smul_eq_mul, lfppDist]
    rw [dist_cj hω]
  have key := ae_eq_comp_of_tendstoInProbLU (T := fun p : ℂ × ℂ => (star p.1, star p.2))
    (fun R p hp => by
      obtain ⟨h1, h2⟩ := hp
      rw [mem_closedBall_zero_iff] at h1 h2
      refine ⟨?_, ?_⟩ <;> rw [mem_closedBall_zero_iff, norm_star'] <;> assumption) hX hX' hXX'
  filter_upwards [key] with ω hω u v
  exact hω (u, v)

/-! ### The reflection `z ↦ conj z + π i` -/

def tau (z : ℂ) : ℂ := star z + (Real.pi : ℝ) * Complex.I

theorem tau_tau (z : ℂ) : tau (tau z) = z := by
  apply Complex.ext <;> simp [tau]
theorem tau_cont : Continuous tau := continuous_star.add continuous_const
theorem tau_dist (z w : ℂ) : dist (tau z) (tau w) = dist z w := by
  rw [tau, tau, dist_add_right, dist_eq_norm, dist_eq_norm, ← star_sub, norm_star']

/-- The reflected distribution. -/
def tauD (h : DistC) : DistC := cjD (affineComp 1 ((Real.pi : ℝ) * Complex.I) h)

theorem tauD_apply (h : DistC) (φ ψ : TestC) (e : ∀ z, ψ z = φ (tau z)) : tauD h φ = h ψ := by
  rw [tauD, cjD_apply, affineComp_apply]
  simp only [one_pow, inv_one, one_mul]
  congr 1
  refine TestFunction.ext fun z => ?_
  rw [testAffinePull_apply _ _ one_ne_zero, e, cjT_apply]
  congr 1
  apply Complex.ext <;> simp [tau]

theorem wp_tau (hh : IsWholePlaneGFF h P) : IsWholePlaneGFF (fun ω => tauD (h ω)) P := wp_cj (hh.affineComp one_pos _)

theorem metric_tau (hN : NormalizedProxy proxy) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → DistC} (hh : IsWholePlaneGFF h P) : ∀ᵐ ω ∂P, ∀ u v : ℂ, P126.mt (tauD (h ω)) u v = P126.mt (h ω) (tau u) (tau v) := by
  filter_upwards [metric_cj hN.2 (hh.affineComp one_pos ((Real.pi : ℝ) * Complex.I)),
    hN.1.coord P h (SmallGammaGeodesics.CC.isGFFPlusCont_of_wp hh) 1 one_pos ((Real.pi : ℝ) * Complex.I)] with ω h1 h2 u v
  have h3 := h2 (star u) (star v)
  rw [Real.log_one, mul_zero, addConst, show (ContinuousMap.const ℂ (0 : ℝ)) = 0 from rfl, addFun_zero] at h3
  simp only [Complex.ofReal_one, one_mul] at h3
  unfold P126.mt tauD
  rw [h1, ← h3]; rfl

end CriticalFK.P129
