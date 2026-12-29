import CriticalFK.P384Words
import CriticalFK.P384Series
import CriticalFK.S19StatementsAnalytic2

/-! P384: U10.5-volume, page 174. The mean volume, the derivative of the
partition function, and both equivalents, without hypotheses. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology Classical
namespace CriticalFK.P384
open F14 S19

/-- Real coefficient of the disk series. -/
def co (p n : ℕ) : ℝ := (S03.diskCoefficient p n).toReal

theorem co_nonneg (p n : ℕ) : 0 ≤ co p n := ENNReal.toReal_nonneg

theorem coeff_ne_top (p n : ℕ) : S03.diskCoefficient p n ≠ ∞ := by
  obtain ⟨a, ha⟩ := P71.coefficient_nat p n
  rw [ha]; exact ENNReal.natCast_ne_top a

theorem part_ne_top (p : ℕ) : S03.diskPartition p S03.X ≠ ∞ := by
  rw [partition_eq]; exact (partition_finite p).ne

theorem moment_ne_top (p : ℕ) :
    ∑' N, S03.diskCoefficient p N * (ENNReal.ofReal S03.X ^ N * (N : ℝ≥0∞)) ≠ ∞ := by
  rw [← disk_test p S03.X (fun N => (N : ℝ≥0∞))]
  have h := (mean_volume_finite p).ne
  rw [← mean_eq, meanVolume, S03.criticalDisk, lintegral_critical] at h
  intro ht
  rw [ht, ENNReal.mul_top (ENNReal.inv_ne_zero.2 (part_ne_top p))] at h
  exact h rfl

theorem term_eq (p : ℕ) {x : ℝ} (hx : 0 ≤ x) (n k : ℕ) :
    (S03.diskCoefficient p n * (ENNReal.ofReal x ^ n * (k : ℝ≥0∞))).toReal =
      co p n * x ^ n * k := by
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hx,
    ENNReal.toReal_natCast, co, mul_assoc]

theorem sum_X (p : ℕ) : Summable fun n => co p n * S03.X ^ n := by
  have h : ∑' N, S03.diskCoefficient p N * (ENNReal.ofReal S03.X ^ N * ((1 : ℕ) : ℝ≥0∞)) ≠ ∞ := by
    have := part_ne_top p
    rw [P71.partition_expansion] at this
    simpa using this
  have := ENNReal.summable_toReal h
  simp only [term_eq p P75.X_pos.le] at this
  simpa only [Nat.cast_one, mul_one] using this

theorem moment_X (p : ℕ) : Summable fun n => co p n * S03.X ^ n * n := by
  have := ENNReal.summable_toReal (moment_ne_top p)
  simpa only [term_eq p P75.X_pos.le] using this

theorem F_series (p : ℕ) {x : ℝ} (hx : 0 ≤ x) : S03.F p x = ∑' n, co p n * x ^ n := by
  rw [S03.F, P71.partition_expansion, ENNReal.tsum_toReal_eq fun n =>
    ENNReal.mul_ne_top (coeff_ne_top p n) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
  exact tsum_congr fun n => by
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hx, co]

/-- The mean volume as a quotient of two series, up to the critical point. -/
theorem mean_series (p : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (∫⁻ d, (S03.diskVolume d : ℝ≥0∞) ∂ S03.boltzmannDisk p x).toReal =
      (∑' n, co p n * x ^ n * n) / S03.F p x := by
  rw [lintegral_critical, disk_test p x (fun N => (N : ℝ≥0∞)), ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.tsum_toReal_eq fun n => ENNReal.mul_ne_top (coeff_ne_top p n)
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (ENNReal.natCast_ne_top n))]
  simp only [term_eq p hx]
  rw [S03.F, div_eq_mul_inv, mul_comm]

theorem point_mem {u : ℝ} (hu : S03.cStar < u) : 1 / (2 * u) ∈ Ioo 0 S03.X := by
  have hc := P75.cStar_pos
  have hX := P75.X_pos
  have h := P75.cStar_mul_X
  refine ⟨by have := hc.trans hu; positivity, ?_⟩
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

theorem F_deriv (p : ℕ) {u : ℝ} (hu : S03.cStar < u) :
    deriv (fun u => S03.F p (1 / (2 * u))) u =
      (∑' n, co p n * (n * (1 / (2 * u)) ^ (n - 1))) * (-(1 / (2 * u)) / u) := by
  have hx := point_mem hu
  have h1 := series_deriv P75.X_pos (co_nonneg p) (sum_X p) (moment_X p) hx
  have h2 : HasDerivAt (S03.F p) (∑' n, co p n * (n * (1 / (2 * u)) ^ (n - 1))) (1 / (2 * u)) := by
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using F_series p hy.1.le
  exact (h2.comp u (inv_deriv (P75.cStar_pos.trans hu))).deriv

theorem volume_mean (p : ℕ) {c : ℝ} (hc : c > S03.cStar) :
    (∫ d, (S03.diskVolume d : ℝ) ∂ S03.boltzmannDisk p (1 / (2 * c))) =
      -c * deriv (fun u => S03.F p (1 / (2 * u))) c / S03.F p (1 / (2 * c)) := by
  have hx := point_mem hc
  have hc0 : 0 < c := P75.cStar_pos.trans hc
  have h1 : (∫ d, (S03.diskVolume d : ℝ) ∂ S03.boltzmannDisk p (1 / (2 * c))) =
      (∫⁻ d, (S03.diskVolume d : ℝ≥0∞) ∂ S03.boltzmannDisk p (1 / (2 * c))).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun d => Nat.cast_nonneg _)
      (measurable_of_countable _).aestronglyMeasurable]
    simp only [ENNReal.ofReal_natCast]
  rw [h1, mean_series p hx.1.le, F_deriv p hc]
  congr 1
  simp only [moment_shift hx.1, tsum_mul_left]
  have := hx.1.ne'
  generalize 1 / (2 * c) = x at *
  field_simp

theorem volume_limit (p : ℕ) : ∃ d : ℝ,
    Tendsto (fun c => deriv (fun u => S03.F p (1 / (2 * u))) c)
      (𝓝[>] S03.cStar) (𝓝 d) ∧ V p = -S03.cStar * d / S03.F p S03.X := by
  have hc := P75.cStar_pos
  have hX := P75.X_pos
  have hcX : 1 / (2 * S03.cStar) = S03.X := by
    rw [div_eq_iff (by positivity)]; linarith [P75.cStar_mul_X]
  refine ⟨S03.X⁻¹ * (∑' n, co p n * S03.X ^ n * n) * (-S03.X / S03.cStar), ?_, ?_⟩
  · have hcont : Tendsto (fun u : ℝ => 1 / (2 * u)) (𝓝 S03.cStar) (𝓝 S03.X) := by
      have := (inv_deriv hc).continuousAt.tendsto
      rwa [hcX] at this
    have h1 : Tendsto (fun u : ℝ => 1 / (2 * u)) (𝓝[>] S03.cStar) (𝓝[<] S03.X) := by
      refine tendsto_nhdsWithin_iff.2 ⟨hcont.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with u hu using (point_mem hu).2
    have h2 : Tendsto (fun u : ℝ => -(1 / (2 * u)) / u) (𝓝[>] S03.cStar)
        (𝓝 (-S03.X / S03.cStar)) :=
      ((hcont.neg.div tendsto_id hc.ne')).mono_left nhdsWithin_le_nhds
    refine (((series_deriv_limit hX (co_nonneg p) (moment_X p)).comp h1).mul h2).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu using (F_deriv p hu).symm
  · rw [V, meanVolume, S03.criticalDisk, mean_series p hX.le]
    congr 1
    field_simp

theorem volume_first : Tendsto (fun p => V p / (S03.cStar ^ 2 / (4 * S03.f p))) atTop (𝓝 1) := by
  simp only [V, mean_eq, f_eq, ← critC]
  exact mean_volume_asymptotic

theorem volume_second : Tendsto (fun p : ℕ => V p / (Real.pi ^ 2 / 4 * p ^ 2 / Real.log p))
    atTop (𝓝 1) := by
  have h := volume_first.mul (criticalF_asymptotic.inv₀ one_ne_zero)
  rw [inv_one, mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with p hp
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  have hl := (Real.log_pos hp1).ne'
  have hf := (criticalF_pos partition_finite p).ne'
  have hpi := Real.pi_ne_zero
  rw [f_eq, P75.cStar_sq]
  field_simp

/-- U10.5-volume, page 174. -/
theorem U10_5_volume_of : CriticalFK.S19.U10_5_volume :=
  ⟨(mean_eq 0).trans mean_volume_zero,
    fun p hp => by rw [mean_eq]; exact ⟨mean_volume_positive p hp, mean_volume_finite p⟩,
    fun p _ _ hc => volume_mean p hc, fun p _ => volume_limit p, volume_first, volume_second⟩

end CriticalFK.P384
