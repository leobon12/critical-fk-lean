import CriticalFK.P207DominatedMoments

/-! The common full event for the dominated Gaussian regularity estimate.
The summation is over countable spatial grids and rational exponents. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint Metric LQGMetric
open scoped ENNReal NNReal

namespace CriticalFK.P207
open S10 P202 InteractingSLE.Sobolev

variable {U : Window} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {h : Ω → Fld U}

theorem gaussian_ae_total (hU : ZBAdmissible U) (hmh : Measurable h)
    (hg : ∀ φ : Test U, HasGaussianLaw (fun ω => h ω φ) P)
    (hc : ∀ φ : Test U, (∫ ω, h ω φ ∂P) = 0)
    (hcov : ∀ φ : Test U, Var[fun ω => h ω φ; P] ≤ greenCov (points U) φ φ) {ε : ℝ} (hε : 0 < ε) (R : ℕ) :
    ∃ p : ℝ, 1 < p ∧ ∀ᵐ ω ∂P, total U p (2 - ε) R (h ω) ≠ ⊤ := by
  set p : ℝ := 6 / ε + 1 with hp
  have hp1 : 1 < p := by rw [hp]; linarith [div_pos (by norm_num : (0 : ℝ) < 6) hε]
  have hp0 : 0 < p := one_pos.trans hp1
  have hpe : 3 ≤ ε / 2 * p := by
    have : ε / 2 * p = 3 + ε / 2 := by rw [hp]; field_simp; ring
    linarith
  set q : ℝ≥0 := 2 + ⟨4 / ε, by positivity⟩ with hq
  have hqr : (q : ℝ) = 2 + 4 / ε := by rw [hq]; rfl
  have hq0 : (0 : ℝ) < q := by rw [hqr]; positivity
  have hq2 : (q : ℝ)⁻¹ ≤ ε / 4 := by
    rw [show ε / 4 = (4 / ε)⁻¹ by rw [inv_div]]
    exact inv_anti₀ (by positivity) (by rw [hqr]; linarith)
  have hR' : (0 : ℝ) < 2 * (R + 1) + 4 := by positivity
  obtain ⟨A, hA, hvar⟩ := exists_variance hU hR' (q := q) (by rw [hq]; exact le_self_add)
  set M : ℝ≥0∞ := wm 1 univ * (2 * gaussMoment p) with hM
  have hMt : M ≠ ⊤ := ENNReal.mul_ne_top wm_one_lt_top.ne (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (gaussMoment_ne_top hp0))
  refine ⟨p, hp1, ?_⟩
  have hml : ∀ n i, Measurable fun ω => lim U p (pointOf R n i) (rho n) (h ω) := fun n i =>
    (measurable_lim U p _ _).comp hmh
  have h1 : ∀ n, ∀ i ∈ grid R n, ∫⁻ ω, wt p (2 - ε) n * lim U p (pointOf R n i) (rho n) (h ω) ∂P ≤
      M * ENNReal.ofReal ((16 * A) ^ p * rho n ^ 3) := fun n i hi => by
    have hρ := rho_pos n
    have hρ1 := rho_le n
    rw [lintegral_const_mul _ (hml n i)]
    have h2 := gaussian_mean_lim_le hmh hg hc hcov (s := 16 * A * rho n ^ (2 - ε / 2)) hρ hp0 (by positivity) (pointOf R n i)
      fun φ hφ1 hφ0 => by
        refine (hvar φ (pointOf R n i) (4 * rho n) (by positivity) ?_ hφ1 hφ0).trans ?_
        · refine closedBall_subset_closedBall' ?_
          rw [dist_zero_right]
          linarith [norm_pointOf hi]
        · exact pow_le_pow_left₀ (by positivity) (scale_le hρ hρ1 hA hq0 hq2) 2
    refine (mul_le_mul_right h2 _).trans ?_
    rw [← hM, mul_left_comm]
    refine mul_le_mul_right ?_ _
    unfold wt
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le, ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le,
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (weight_le hρ hρ1 hA hpe)
  have h2 : ∀ n, ∫⁻ ω, ∑ i ∈ grid R n, wt p (2 - ε) n * lim U p (pointOf R n i) (rho n) (h ω) ∂P ≤
      M * ENNReal.ofReal ((16 * A) ^ p * (4 * (R + 1) ^ 2) * (1 / 2) ^ n) := fun n => by
    rw [lintegral_finsetSum _ fun i _ => (hml n i).const_mul _]
    refine (Finset.sum_le_card_nsmul _ _ _ (h1 n)).trans (le_of_eq ?_)
    rw [nsmul_eq_mul, mul_left_comm, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 2
    have hc : ((grid R n).card : ℝ) = (2 * size R n) ^ 2 := by
      unfold P202.grid; rw [Finset.card_product, Finset.card_range]; push_cast; ring
    have hs := rho_size R n
    rw [hc, show (1 / 2 : ℝ) ^ n = rho n from rfl, ← hs]
    ring
  have h3 : ∫⁻ ω, total U p (2 - ε) R (h ω) ∂P ≠ ⊤ := by
    unfold total
    rw [lintegral_tsum fun n => (Finset.measurable_sum _ fun i _ => (hml n i).const_mul _).aemeasurable]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum h2)
    rw [ENNReal.tsum_mul_left]
    refine ENNReal.mul_ne_top hMt ?_
    have hs : Summable fun n : ℕ => (16 * A) ^ p * (4 * ((R : ℝ) + 1) ^ 2) * (1 / 2) ^ n :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs]
    exact ENNReal.ofReal_ne_top
  have hmt : Measurable fun ω => total U p (2 - ε) R (h ω) :=
    Measurable.tsum fun n => Finset.measurable_sum _ fun i _ => (hml n i).const_mul _
  filter_upwards [ae_lt_top hmt h3] with ω hω using hω.ne

/-- **Regularity of the zero-boundary field**, uniform up to the boundary. -/
theorem gaussian_ae_zero_regular (hU : ZBAdmissible U) (hmh : Measurable h)
    (hg : ∀ φ : Test U, HasGaussianLaw (fun ω => h ω φ) P)
    (hc : ∀ φ : Test U, (∫ ω, h ω φ ∂P) = 0)
    (hcov : ∀ φ : Test U, Var[fun ω => h ω φ; P] ≤ greenCov (points U) φ φ) :
    ∀ᵐ ω ∂P, ∀ (R : ℕ) (ε : ℚ), 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ φ : PlaneTest, NormalizedTest φ → ∀ z : ℂ, ‖z‖ ≤ R →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 → closedBall z δ ⊆ points U →
        |h ω (scaledTest U φ z δ)| ≤ C * δ ^ (2 - (ε : ℝ)) := by
  refine ae_all_iff.2 fun R => ae_all_iff.2 fun ε => ?_
  by_cases hε : 0 < ε
  · have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
    obtain ⟨p, hp, hT⟩ := gaussian_ae_total hU hmh hg hc hcov hε' R
    filter_upwards [hT] with ω hω _
    exact bound_of_total U hp (by linarith) hω
  · exact ae_of_all _ fun ω h => absurd h hε

end CriticalFK.P207
