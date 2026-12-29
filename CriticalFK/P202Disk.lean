import CriticalFK.P202Regularity
import CriticalFK.P202Small
import CriticalFK.S10StatementsReconstruction

/-! P202: the disk clause of U6.1c. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint Metric LQGMetric
open scoped ENNReal NNReal

namespace CriticalFK.P202
open S10

section mean
variable {U : Window} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Fld U}

theorem mean_lim_le (hh : IsZeroBoundaryGFF U h P) {p s ρ : ℝ} (hρ : 0 < ρ) (hp : 0 < p) (hs : 0 ≤ s) (g : ℂ)
    (hv : ∀ φ : Test U, (∀ x, |φ x| ≤ 1) → (∀ x ∉ closedBall g (4 * ρ), φ x = 0) → greenCov (points U) φ φ ≤ s ^ 2) :
    ∫⁻ ω, lim U p g ρ (h ω) ∂P ≤ wm 1 univ * (2 * gaussMoment p) * ENNReal.ofReal s ^ p := by
  have h1 : ∀ m, ∫⁻ ω, avg ρ p (theta U g ρ m) (h ω) ∂P ≤ wm 1 univ * (2 * gaussMoment p) * ENNReal.ofReal s ^ p := by
    intro m
    refine mean_avg_le hh hρ hp hs _ fun t ht φ hφ => hv φ (fun x => ?_) (fun x hx => ?_)
    · rw [hφ, abs_mul]
      calc |theta U g ρ m x| * |t x| ≤ 1 * 1 := mul_le_mul (abs_theta U g ρ m x) (ht x) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    · rw [mem_closedBall, not_le] at hx
      rw [hφ, theta_apply, cutAt_zero hρ hx.le, mul_zero, zero_mul]
  refine (lintegral_liminf_le fun m => (measurable_avg ρ p (theta U g ρ m)).comp hh.measurable).trans ?_
  exact (liminf_le_liminf (Eventually.of_forall h1)).trans (le_of_eq (liminf_const _))

theorem scale_le {ρ ε A : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hA : 0 ≤ A) {q : ℝ} (hq : 0 < q) (hq2 : q⁻¹ ≤ ε / 4) : A * ((4 * ρ) ^ 2) ^ (1 - q⁻¹) ≤ 16 * A * ρ ^ (2 - ε / 2) := by
  have h0 : 0 < q⁻¹ := inv_pos.2 hq
  rw [mul_pow, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast ρ 2, ← Real.rpow_mul hρ.le]
  have h1 : ((4 : ℝ) ^ 2) ^ (1 - q⁻¹) ≤ 16 := by
    calc ((4 : ℝ) ^ 2) ^ (1 - q⁻¹) ≤ ((4 : ℝ) ^ 2) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 16 := by rw [Real.rpow_one]; norm_num
  have h2 : ρ ^ (((2 : ℕ) : ℝ) * (1 - q⁻¹)) ≤ ρ ^ (2 - ε / 2) :=
    Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by push_cast; linarith)
  calc A * (((4 : ℝ) ^ 2) ^ (1 - q⁻¹) * ρ ^ (((2 : ℕ) : ℝ) * (1 - q⁻¹))) ≤ A * (16 * ρ ^ (2 - ε / 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (by positivity) (by norm_num)) hA
    _ = _ := by ring

/-- One scale of the sum. -/
theorem weight_le {ρ ε A p : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hA : 0 ≤ A) (hpe : 3 ≤ ε / 2 * p) :
    (ρ ^ (-(2 - ε))) ^ p * (16 * A * ρ ^ (2 - ε / 2)) ^ p ≤ (16 * A) ^ p * ρ ^ 3 := by
  rw [Real.mul_rpow (by positivity) (by positivity), mul_left_comm, ← Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_add hρ, ← Real.rpow_mul hρ.le]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by push_cast; linarith)

theorem ae_total (hU : ZBAdmissible U) (hh : IsZeroBoundaryGFF U h P) {ε : ℝ} (hε : 0 < ε) (R : ℕ) :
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
    (measurable_lim U p _ _).comp hh.measurable
  have h1 : ∀ n, ∀ i ∈ grid R n, ∫⁻ ω, wt p (2 - ε) n * lim U p (pointOf R n i) (rho n) (h ω) ∂P ≤
      M * ENNReal.ofReal ((16 * A) ^ p * rho n ^ 3) := fun n i hi => by
    have hρ := rho_pos n
    have hρ1 := rho_le n
    rw [lintegral_const_mul _ (hml n i)]
    have h2 := mean_lim_le hh (s := 16 * A * rho n ^ (2 - ε / 2)) hρ hp0 (by positivity) (pointOf R n i)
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
      unfold grid; rw [Finset.card_product, Finset.card_range]; push_cast; ring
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
theorem ae_zero_regular (hU : ZBAdmissible U) (hh : IsZeroBoundaryGFF U h P) :
    ∀ᵐ ω ∂P, ∀ (R : ℕ) (ε : ℚ), 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ φ : PlaneTest, NormalizedTest φ → ∀ z : ℂ, ‖z‖ ≤ R →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 → closedBall z δ ⊆ points U →
        |h ω (scaledTest U φ z δ)| ≤ C * δ ^ (2 - (ε : ℝ)) := by
  refine ae_all_iff.2 fun R => ae_all_iff.2 fun ε => ?_
  by_cases hε : 0 < ε
  · have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
    obtain ⟨p, hp, hT⟩ := ae_total hU hh hε' R
    filter_upwards [hT] with ω hω _
    exact bound_of_total U hp (by linarith) hω
  · exact ae_of_all _ fun ω h => absurd h hε
end mean

/-- A constant function tested against a small test. -/
theorem const_scaled (U : Window) (c : ℝ) {φ : PlaneTest} (hφ : NormalizedTest φ) {z : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hB : closedBall z δ ⊆ points U) : |∫ w, c * scaledTest U φ z δ w| ≤ |c| * Real.pi * δ ^ 2 := by
  let ψ : ℂ → ℝ := fun w => φ ((w - z) / (δ : ℂ))
  have hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ := φ.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hψ0 : Function.support ψ ⊆ closedBall z δ := fun w hw => by
    have h1 := hφ.1 (subset_tsupport _ (hw : φ ((w - z) / (δ : ℂ)) ≠ 0))
    rw [mem_closedBall_zero_iff, norm_quot hδ, div_le_one hδ] at h1
    exact h1
  have hts : tsupport ψ ⊆ closedBall z δ := closure_minimal hψ0 isClosed_closedBall
  have h1 : ∀ w, scaledTest U φ z δ w = ψ w := by
    have hex : ∃ χ : Test U, ∀ w, χ w = ψ w :=
      ⟨⟨ψ, hψ, (isCompact_closedBall z δ).of_isClosed_subset (isClosed_tsupport _) hts, hts.trans hB⟩, fun _ => rfl⟩
    exact Classical.epsilon_spec (p := fun χ : Test U => ∀ w, χ w = ψ w) hex
  have h0 : ∀ w ∉ closedBall z δ, c * scaledTest U φ z δ w = 0 := fun w hw => by
    rw [h1, Function.notMem_support.1 fun h => hw (hψ0 h), mul_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0]
  have h2 := norm_setIntegral_le_of_norm_le_const (μ := (volume : Measure ℂ)) (C := |c|)
    (f := fun w => c * scaledTest U φ z δ w) (isCompact_closedBall z δ).measure_lt_top fun w _ => by
      rw [h1, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (hφ.2 _).1
  refine h2.trans (le_of_eq ?_)
  rw [measureReal_def, Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hδ.le]
  simp only [ENNReal.coe_toReal, NNReal.coe_real_pi]
  ring

/-- **The free field with constant boundary value is regular.** -/
theorem ae_regular {U : Window} (hU : ZBAdmissible U) (c : ℝ) :
    ∀ᵐ h ∂gffLaw U (fun _ => c), NegativeRegularity h := by
  have hprob := isProbability_gff hU c
  have hG := ((Lib.N25_2.gff_iff (locInt_const c _)).1 (Lib.N25_2.gff_gffLaw hU (locInt_const c _))).2.2
  filter_upwards [ae_zero_regular hU hG] with h hh K hK _ ε hε
  obtain ⟨R, hR⟩ : ∃ R : ℕ, ∀ z ∈ K, ‖z‖ ≤ R := by
    obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
    obtain ⟨R, hR⟩ := exists_nat_ge r
    exact ⟨R, fun z hz => (mem_closedBall_zero_iff.1 (hr hz)).trans hR⟩
  obtain ⟨C, hC, hb⟩ := hh R ε hε
  have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
  refine ⟨C + |c| * Real.pi, by positivity, fun φ hφ z hz δ hδ hδ1 hB => ?_⟩
  have h1 := hb φ hφ z (hR z hz) δ hδ hδ1 hB
  have h2 : (id h - regular U fun _ => c) (scaledTest U φ z δ) =
      h (scaledTest U φ z δ) - ∫ w, c * scaledTest U φ z δ w := by
    show h (scaledTest U φ z δ) - regular U (fun _ => c) (scaledTest U φ z δ) = _
    rw [Lib.N25_2.regular_apply (locInt_const c _)]
  rw [h2] at h1
  have h3 := const_scaled U c hφ hδ hB
  have h4 : δ ^ 2 ≤ δ ^ (2 - (ε : ℝ)) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by push_cast; linarith)
  have h5 : |c| * Real.pi * δ ^ 2 ≤ |c| * Real.pi * δ ^ (2 - (ε : ℝ)) := mul_le_mul_of_nonneg_left h4 (by positivity)
  show |h (scaledTest U φ z δ)| ≤ (C + |c| * Real.pi) * δ ^ (2 - (ε : ℝ))
  have h6 := abs_sub_abs_le_abs_sub (h (scaledTest U φ z δ)) (∫ w, c * scaledTest U φ z δ w)
  nlinarith

/-- **U6.1c, the disk clause.** -/
theorem U6_1c_disk_of (h1 : CriticalFK.S10.U6_1a) : CriticalFK.S10.U6_1c_disk := fun _ hU c =>
  (ae_regular (admissible_of_dirichlet hU) c).and (ae_small h1 hU c)

end CriticalFK.P202
