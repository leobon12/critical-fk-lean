import CriticalFK.P83Density
import CriticalFK.P83Parity
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! E3.8: the uniform local limit theorem for the critical disk volume. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace CriticalFK.P83
open CriticalFK.S03

variable (hpr : ∀ p : ℕ, IsProbabilityMeasure (criticalDisk p))
include hpr

lemma prob_volumeLaw (p : ℕ) : IsProbabilityMeasure (volumeLaw p) := by
  have := hpr p; unfold volumeLaw; infer_instance

/-- The volume law as a mass function on the integers. -/
def volumePMF (p : ℕ) : PMF ℤ :=
  haveI := prob_volumeLaw hpr p; (volumeLaw p).toPMF

lemma volumePMF_apply (p : ℕ) (j : ℤ) : volumePMF hpr p j = volumeLaw p {j} := by
  have := prob_volumeLaw hpr p
  exact Measure.toPMF_apply _ _

lemma atom_volume (p : ℕ) (j : ℤ) : F05.atom (volumePMF hpr p) j = volumeMass p j := by
  rw [F05.atom, volumePMF_apply]; rfl

lemma characteristic_volume (p : ℕ) (u : ℝ) :
    F05.characteristic (volumePMF hpr p) u = diskChar p u := by
  have := hpr p
  have := prob_volumeLaw hpr p
  have hm : Measurable (fun D : Disk p => (diskVolume D : ℤ)) := measurable_of_countable _
  have hf : Measurable (fun k : ℤ => F05.phase (u*k)) := measurable_of_countable _
  have h1 : diskChar p u = ∫ k : ℤ, F05.phase (u*k) ∂volumeLaw p := by
    rw [volumeLaw, integral_map hm.aemeasurable hf.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun D => ?_)
    simp only [F05.phase, mul_comm Complex.I, Int.cast_natCast]
  rw [h1, integral_countable
    (Integrable.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ fun k => by simp))]
  refine tsum_congr fun k => ?_
  rw [F05.atom, volumePMF_apply, Complex.real_smul]; rfl

lemma lattice_volume (p : ℕ) : F05.OnLattice (volumePMF hpr p) p 2 := by
  intro k hk
  by_contra hn
  apply hk
  have := prob_volumeLaw hpr p
  have h := volume_parity_of p k (Or.inr fun hkp => hn ⟨(k-p)/2, by omega⟩)
  rw [volumePMF_apply]
  exact (ENNReal.toReal_eq_zero_iff _).mp h |>.resolve_right (measure_ne_top _ _)

omit hpr in
/-- Pointwise convergence of the rescaled characteristic functions. -/
lemma char_tendsto (h37 : E3_7) (u : ℝ) :
    Tendsto (fun p : ℕ => diskChar p (u*v p)) atTop
      (𝓝 (charFun (inverseExponentialLaw (Real.pi/√8)) u)) := by
  obtain ⟨hp, hν, -, -, -, hw⟩ := h37
  have split : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
      ∫ x, F05.phase (u*x) ∂μ =
        ((∫ x, Real.cos (u*x) ∂μ : ℝ):ℂ) + ((∫ x, Real.sin (u*x) ∂μ : ℝ):ℂ)*Complex.I := by
    intro μ _
    have hc : Integrable (fun x => Real.cos (u*x)) μ := Integrable.of_bound (by fun_prop) 1
      (ae_of_all _ fun x => by simpa using Real.abs_cos_le_one _)
    have hs : Integrable (fun x => Real.sin (u*x)) μ := Integrable.of_bound (by fun_prop) 1
      (ae_of_all _ fun x => by simpa using Real.abs_sin_le_one _)
    rw [← integral_complex_ofReal, ← integral_complex_ofReal, ← integral_mul_const,
      ← integral_add hc.ofReal (hs.ofReal.mul_const _)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [F05.phase, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hC := hw (BoundedContinuousFunction.ofNormedAddCommGroup (fun x => Real.cos (u*x))
    (by fun_prop) 1 fun x => by simpa using Real.abs_cos_le_one _)
  have hS := hw (BoundedContinuousFunction.ofNormedAddCommGroup (fun x => Real.sin (u*x))
    (by fun_prop) 1 fun x => by simpa using Real.abs_sin_le_one _)
  simp only [BoundedContinuousFunction.coe_ofNormedAddCommGroup] at hC hS
  have hlim := ((Complex.continuous_ofReal.tendsto _).comp hC).add
    (((Complex.continuous_ofReal.tendsto _).comp hS).mul_const Complex.I)
  rw [← split] at hlim
  have e : charFun (inverseExponentialLaw (Real.pi/√8)) u =
      ∫ x, F05.phase (u*x) ∂inverseExponentialLaw (Real.pi/√8) := by
    rw [charFun_apply_real]; simp [F05.phase]
  rw [e]
  refine hlim.congr fun p => ?_
  have := hp p
  have hm : Measurable (fun D : Disk p => v p*(diskVolume D : ℝ)) := measurable_of_countable _
  have hpm : IsProbabilityMeasure (scaledVolumeLaw p (v p)) := by
    unfold scaledVolumeLaw; infer_instance
  have hs := split (scaledVolumeLaw p (v p))
  simp only [Function.comp_apply]
  rw [← hs, scaledVolumeLaw,
    integral_map hm.aemeasurable (by have := F05.continuous_phase; fun_prop)]
  refine integral_congr_ae (ae_of_all _ fun D => ?_)
  simp only [F05.phase]
  congr 1; push_cast; ring

omit hpr in
lemma v_pos {p : ℕ} (hp : 2 ≤ p) : 0 < v p := F05.volumeScale_pos p hp

/-- Integrable envelope on the rescaled frequency axis. -/
lemma char_envelope (hF : U3_fourier) :
    ∃ M : ℝ, 0 < M ∧ ∃ P : ℕ, 2 ≤ P ∧ ∀ p : ℕ, P ≤ p → ∀ u : ℝ,
      |u| * v p ≤ Real.pi/2 → ‖diskChar p (u*v p)‖ ≤ M*(1+u^2)⁻¹ := by
  obtain ⟨C, K, -, -, -, -, P, hC, hK, -, -, -, -, -, -, hP, hb, -⟩ := hF 8 (by norm_num)
  refine ⟨(1+K^2)+C*(1+1/K^2), by positivity, P, hP, fun p hp u hu => ?_⟩
  have hv := v_pos (hP.trans hp)
  have hu1 : 0 < 1+u^2 := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hu1]
  have hu2 : |u|^2 = u^2 := sq_abs u
  rcases le_total K |u| with h | h
  · have hu0 : 0 < |u| := hK.trans_le h
    have e : |u*v p| = |u| * v p := by rw [abs_mul, abs_of_pos hv]
    have h1 := hb p hp (u*v p) (by rw [e]; gcongr) (by rw [e]; exact hu)
    have e2 : (v p/|u*v p|)^((8:ℝ)/4) = 1/u^2 := by
      rw [e, show (8:ℝ)/4 = (2:ℕ) by norm_num, Real.rpow_natCast, ← hu2]; field_simp
    rw [e2] at h1
    have hune : u ≠ 0 := abs_pos.mp hu0
    have hq : 0 < u^2 := by rw [← hu2]; positivity
    have h3 : 1/u^2 ≤ 1/K^2 := by
      rw [← hu2]; gcongr
    calc ‖diskChar p (u*v p)‖*(1+u^2) ≤ C*(1/u^2)*(1+u^2) := by gcongr
      _ = C*(1+1/u^2) := by field_simp; ring
      _ ≤ C*(1+1/K^2) := by gcongr
      _ ≤ _ := by linarith [sq_nonneg K]
  · have h1 : ‖diskChar p (u*v p)‖ ≤ 1 := by
      rw [← characteristic_volume hpr]; exact F05.norm_characteristic_le_one _ _
    have h2 : u^2 ≤ K^2 := by rw [← hu2]; gcongr
    have h3 : 0 < C*(1+1/K^2) := by positivity
    nlinarith

omit hpr in
theorem E3_8_of (h37 : S03.E3_7) (hF : S03.U3_fourier) : S03.E3_8 := by
  have hpr := h37.1
  have hν : IsProbabilityMeasure (inverseExponentialLaw (Real.pi/√8)) := h37.2.1
  have hs : 0 < Real.pi/√8 := by positivity
  set φ := charFun (inverseExponentialLaw (Real.pi/√8))
  obtain ⟨M, hM, P, hP, hb⟩ := char_envelope hpr hF
  have hv0 : Tendsto v atTop (𝓝 0) := by
    have h := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    have := h.pow 2
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at this
    refine this.congr fun p => ?_
    simp [v, div_pow]
  have hsmall : ∀ u : ℝ, ∀ᶠ p : ℕ in atTop, |u| * v p ≤ Real.pi/2 := by
    intro u
    have h := hv0.const_mul |u|
    rw [mul_zero] at h
    exact (h.eventually (gt_mem_nhds (by positivity : 0 < Real.pi/2))).mono fun p hp => hp.le
  have hφb : ∀ u, ‖φ u‖ ≤ M*(1+u^2)⁻¹ := by
    intro u
    refine le_of_tendsto (char_tendsto h37 u).norm ?_
    filter_upwards [hsmall u, eventually_ge_atTop P] with p h1 h2 using hb p h2 u h1
  have hG : Integrable (fun u : ℝ => M*(1+u^2)⁻¹) := integrable_inv_one_add_sq.const_mul M
  have hφi : Integrable φ := hG.mono' measurable_charFun.aestronglyMeasurable (ae_of_all _ hφb)
  have hinv : ∀ x, F05.inverseFourier φ x = (F05.volumeDensity x : ℂ) := by
    intro x; rw [density_eq]; exact inversion hs hφi x
  have hin : ∀ (n : ℕ) (u : ℝ),
      u ∈ F05.window (F05.volumeScale (n+2))⁻¹ 2 ↔ |u| * v (n+2) ≤ Real.pi/2 := by
    intro n u
    have hv := v_pos (p := n+2) (by omega)
    have e : Real.pi*(F05.volumeScale (n+2))⁻¹/((2:ℤ):ℝ) = Real.pi/2/v (n+2) := by
      change Real.pi*(v (n+2))⁻¹/((2:ℤ):ℝ) = _
      push_cast; ring
    rw [F05.window, e, mem_Icc, ← abs_le, le_div_iff₀ hv]
  have hval : ∀ (n : ℕ) (u : ℝ), |u| * v (n+2) ≤ Real.pi/2 →
      F05.truncatedCharacteristic (volumePMF hpr (n+2)) (F05.volumeScale (n+2))⁻¹ 2 u =
        diskChar (n+2) (u*v (n+2)) := by
    intro n u hu
    rw [F05.truncatedCharacteristic, indicator_of_mem ((hin n u).mpr hu),
      characteristic_volume, div_inv_eq_mul]
    rfl
  have hL1 : Tendsto (fun n : ℕ => ∫ u : ℝ,
      ‖F05.truncatedCharacteristic (volumePMF hpr (n+2)) (F05.volumeScale (n+2))⁻¹ 2 u - φ u‖)
      atTop (𝓝 0) := by
    have hz : (0:ℝ) = ∫ _ : ℝ, (0:ℝ) := by simp
    rw [hz]
    refine tendsto_integral_filter_of_dominated_convergence (fun u => 2*(M*(1+u^2)⁻¹)) ?_ ?_
      (hG.const_mul 2) ?_
    · exact Eventually.of_forall fun n =>
        ((F05.integrable_truncatedCharacteristic _ _ _).sub hφi).norm.aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop P] with n hn
      refine ae_of_all _ fun u => ?_
      rw [norm_norm]
      refine (norm_sub_le _ _).trans ?_
      have h1 : ‖F05.truncatedCharacteristic (volumePMF hpr (n+2))
          (F05.volumeScale (n+2))⁻¹ 2 u‖ ≤ M*(1+u^2)⁻¹ := by
        by_cases hu : |u| * v (n+2) ≤ Real.pi/2
        · rw [hval n u hu]; exact hb (n+2) (by omega) u hu
        · rw [F05.truncatedCharacteristic, indicator_of_notMem (fun h => hu ((hin n u).mp h)),
            norm_zero]
          positivity
      linarith [hφb u]
    · refine ae_of_all _ fun u => ?_
      have h1 := ((char_tendsto h37 u).comp (tendsto_add_atTop_nat 2)).sub_const (φ u)
      rw [sub_self] at h1
      have h2 := h1.norm
      rw [norm_zero] at h2
      refine h2.congr' ?_
      filter_upwards [(tendsto_add_atTop_nat 2).eventually (hsmall u)] with n hn
      rw [hval n u hn]; rfl
  have main := F05.volume_parity_local_limit_of_L1 (volumePMF hpr) φ
    (fun n => by exact_mod_cast lattice_volume hpr (n+2)) hφi hinv hL1
  intro eps heps
  obtain ⟨N, hN⟩ := eventually_atTop.mp (main eps heps)
  refine ⟨N+2, by omega, fun p hp j hj => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, p = n+2 := ⟨p-2, by omega⟩
  have h := hN n (by omega) j ⟨(j-(n+2:ℕ))/2, by omega⟩
  rw [atom_volume, density_eq] at h
  exact h.le

end CriticalFK.P83
