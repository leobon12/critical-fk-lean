import CriticalFK.P85RingKernel
import CriticalFK.P70Units
import CriticalFK.P71Disks
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! U3.ringConcentration from the critical disk asymptotics and the sphere partition function. -/
noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology ENNReal Classical
namespace CriticalFK.P85
open CriticalFK.S03

theorem criticalDisk_univ_le (p : ℕ) : criticalDisk p univ ≤ 1 := by
  rw [criticalDisk, P71.boltzmann_univ]
  exact ENNReal.inv_mul_le_one _

instance (p : ℕ) : IsFiniteMeasure (criticalDisk p) :=
  ⟨(criticalDisk_univ_le p).trans_lt ENNReal.one_lt_top⟩

theorem independentDisks_univ_le (k l : ℕ) : independentDisks k l univ ≤ 1 := by
  rw [independentDisks, ← univ_prod_univ, Measure.prod_prod]
  exact mul_le_one' (criticalDisk_univ_le k) (criticalDisk_univ_le l)

instance (k l : ℕ) : IsFiniteMeasure (independentDisks k l) :=
  ⟨(independentDisks_univ_le k l).trans_lt ENNReal.one_lt_top⟩

instance (n k l : ℕ) : IsFiniteMeasure (constrainedPair n k l) := by
  unfold constrainedPair; infer_instance

theorem constrainedPair_toReal_le (n k l : ℕ) : ((constrainedPair n k l) univ).toReal ≤ 1 := by
  refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
  rw [ENNReal.ofReal_one]
  exact ((Measure.restrict_le_self (μ := independentDisks k l)) univ).trans
    (independentDisks_univ_le k l)

/-- The lower end of the perimeter window goes to infinity. -/
theorem window_large {a b : ℝ} (ha : 0 < a) (R : ℝ) : ∃ N : ℕ, 2 ≤ N ∧
    ∀ n k : ℕ, N ≤ n → scaleWindow a b n k → R ≤ (k:ℝ) ∧ 0 < B n := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (P70.B_tendsto.eventually_ge_atTop (R/a))
  refine ⟨max N 2, le_max_right _ _, fun n k hn hw => ?_⟩
  have hB : 0 < B n := (P70.units_positive n ((le_max_right _ _).trans hn)).1
  have h1 := hN n ((le_max_left _ _).trans hn)
  rw [div_le_iff₀ ha] at h1
  have h2 := (le_div_iff₀ hB).mp hw.1
  exact ⟨by nlinarith, hB⟩

theorem central_ratio {k l : ℕ} {e : ℝ} (he : 0 < e) (hk : 1/e^4 ≤ (k:ℝ))
    (h : centralWindow k l) : |(l:ℝ)-k| ≤ e*k := by
  have hk0 : (0:ℝ) < k := lt_of_lt_of_le (by positivity) hk
  refine le_trans h ?_
  have h1 : 1 ≤ e*(k:ℝ)^(1/4:ℝ) := by
    have h2 : (1/e^4)^(1/4:ℝ) ≤ (k:ℝ)^(1/4:ℝ) := rpow_le_rpow (by positivity) hk (by norm_num)
    have h3 : (1/e^4)^(1/4:ℝ) = 1/e := by
      rw [← one_div_pow, ← rpow_natCast, ← rpow_mul (by positivity)]; norm_num
    rw [h3, div_le_iff₀ he] at h2
    linarith
  calc (k:ℝ)^(3/4:ℝ) ≤ (e*(k:ℝ)^(1/4:ℝ)) * (k:ℝ)^(3/4:ℝ) :=
        le_mul_of_one_le_left (by positivity) h1
    _ = e*k := by rw [mul_assoc, ← rpow_add hk0]; norm_num

theorem ratio_uniform (a b eps : ℝ) (ha : 0 < a) (_hab : a < b) (heps : 0 < eps) : ∃ N : ℕ,
    ∀ n k l : ℕ, N ≤ n → scaleWindow a b n k → centralWindow k l → |(l:ℝ)/k-1| ≤ eps := by
  obtain ⟨N, _, hN⟩ := window_large (b := b) ha (1/eps^4)
  refine ⟨N, fun n k l hn hw hc => ?_⟩
  have h1 := (hN n k hn hw).1
  have hk0 : (0:ℝ) < k := lt_of_lt_of_le (by positivity) h1
  rw [div_sub_one hk0.ne', abs_div, abs_of_pos hk0, div_le_iff₀ hk0]
  exact central_ratio heps h1 hc

theorem expected_le {C : ℝ} (hf0 : ∀ p, 0 < f p) (hf : ∀ p, f p ≤ C) {n k : ℕ} (l : ℕ)
    (hk : 1 ≤ k) (hZ : (normalizedZ n)⁻¹ ≤ (n:ℝ)^4) :
    expectedRingCount n k l ≤ 4*C^2*(n:ℝ)^5 * ringKernel k l := by
  have hC : 0 < C := (hf0 0).trans_le (hf 0)
  have hK := ringKernel_nonneg k l
  have hP := constrainedPair_toReal_le n k l
  have hP0 : 0 ≤ ((constrainedPair n k l) univ).toReal := ENNReal.toReal_nonneg
  have hkl : 4*(n:ℝ)/(k+l:ℕ) ≤ 4*n := by
    refine div_le_self (by positivity) ?_
    exact_mod_cast hk.trans (Nat.le_add_right k l)
  have hfk := hf0 k; have hfl := hf0 l
  have h1 : 4*(n:ℝ)/(k+l:ℕ) * ringKernel k l * f k * f l ≤ 4*n*ringKernel k l*C*C := by
    gcongr
    · exact hf k
    · exact hf l
  have h0 : 0 ≤ 4*(n:ℝ)/(k+l:ℕ) * ringKernel k l * f k * f l := by positivity
  unfold expectedRingCount ringPrefactor
  rw [div_eq_mul_inv]
  calc _ ≤ (4*(n:ℝ)/(k+l:ℕ) * ringKernel k l * f k * f l) * (n:ℝ)^4 * 1 := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hZ h0) hP hP0 (by positivity)
    _ ≤ (4*n*ringKernel k l*C*C) * (n:ℝ)^4 * 1 := by gcongr
    _ = _ := by ring

theorem ringTail_le {a b C : ℝ} (ha : 0 < a) (hab : a < b) (hf0 : ∀ p, 0 < f p)
    (hf : ∀ p, f p ≤ C) {n : ℕ} (hn : 1 ≤ n) (hB : 0 < B n) (hBn : B n ≤ n)
    (hZ : (normalizedZ n)⁻¹ ≤ (n:ℝ)^4) :
    ringTail a b n ≤ ENNReal.ofReal
      (48*C^2*(b+1)*(n:ℝ)^6*exp (-(1/16)*sqrt (a*B n))) := by
  have hC : 0 < C := (hf0 0).trans_le (hf 0)
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  set T : ℝ := 48*C^2*(n:ℝ)^5*exp (-(1/16)*sqrt (a*B n)) with hT
  set M : ℕ := ⌊b*B n⌋₊ with hM
  have hrow : ∀ k : ℕ, (∑' l : ℕ, if scaleWindow a b n k ∧ ¬centralWindow k l then
      ENNReal.ofReal (expectedRingCount n k l) else 0) ≤
      if k ∈ Finset.range (M+1) then ENNReal.ofReal T else 0 := by
    intro k
    by_cases hw : scaleWindow a b n k
    swap
    · simp [hw]
    have hk1 : a*B n ≤ k := (le_div_iff₀ hB).mp hw.1
    have hk2 : (k:ℝ) ≤ b*B n := (div_le_iff₀ hB).mp hw.2
    have hk : 1 ≤ k := by
      have : (0:ℝ) < k := lt_of_lt_of_le (by positivity) hk1
      exact_mod_cast this
    have hkM : k ∈ Finset.range (M+1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hk2))
    rw [ite_eq_left hkM]
    calc (∑' l : ℕ, if scaleWindow a b n k ∧ ¬centralWindow k l then
          ENNReal.ofReal (expectedRingCount n k l) else 0)
        ≤ ∑' l : ℕ, ENNReal.ofReal (4*C^2*(n:ℝ)^5) *
            (if ¬centralWindow k l then ENNReal.ofReal (ringKernel k l) else 0) := by
          refine ENNReal.tsum_le_tsum fun l => ?_
          by_cases hc : centralWindow k l
          · simp [hc]
          · rw [ite_eq_left ⟨hw, hc⟩, ite_eq_left hc, ← ENNReal.ofReal_mul (by positivity)]
            exact ENNReal.ofReal_le_ofReal (expected_le hf0 hf l hk hZ)
      _ ≤ ENNReal.ofReal (4*C^2*(n:ℝ)^5) * ENNReal.ofReal (12*exp (-(1/16)*sqrt k)) := by
          rw [ENNReal.tsum_mul_left]; gcongr; exact tail_ennreal k hk
      _ ≤ ENNReal.ofReal T := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have : exp (-(1/16)*sqrt k) ≤ exp (-(1/16)*sqrt (a*B n)) := by
            have := sqrt_le_sqrt hk1
            exact exp_le_exp.mpr (by linarith)
          calc 4*C^2*(n:ℝ)^5*(12*exp (-(1/16)*sqrt k))
              ≤ 4*C^2*(n:ℝ)^5*(12*exp (-(1/16)*sqrt (a*B n))) := by gcongr
            _ = T := by rw [hT]; ring
  refine (ENNReal.tsum_le_tsum hrow).trans ?_
  rw [tsum_eq_sum (s := Finset.range (M+1)) (fun k hk => ite_eq_right hk),
    Finset.sum_congr rfl (fun k hk => ite_eq_left hk), Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hMb : ((M+1:ℕ):ℝ) ≤ (b+1)*n := by
    have := Nat.floor_le (show 0 ≤ b*B n by have := ha.trans hab; positivity)
    have hb := ha.trans hab
    push_cast
    nlinarith
  calc ((M+1:ℕ):ℝ)*T ≤ ((b+1)*n)*T := by gcongr
    _ = _ := by rw [hT]; ring

theorem B_lower {n : ℕ} (hn : 5 ≤ n) (hl : 2 ≤ log n) : sqrt n ≤ B n := by
  unfold B
  have h1 : 1 ≤ 2/π*log n := by
    rw [div_mul_eq_mul_div, le_div_iff₀ pi_pos]; linarith [pi_le_four]
  calc sqrt n = sqrt n * 1 := (mul_one _).symm
    _ ≤ sqrt n * (2/π*log n) := by gcongr
    _ = _ := by ring

theorem tail_limit (A : ℝ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ => A*(n:ℝ)^6*exp (-(1/16)*sqrt (a*sqrt n))) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 24 (sqrt a/16) (by positivity)).comp
    ((tendsto_rpow_atTop (y := 1/4) (by norm_num)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ)))
  have h2 := h.const_mul A
  rw [mul_zero] at h2
  refine h2.congr fun n => ?_
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  simp only [Function.comp_apply]
  rw [← rpow_mul hn, sqrt_mul ha.le, sqrt_eq_rpow (sqrt n), sqrt_eq_rpow (n:ℝ), ← rpow_mul hn]
  rw [show (1/4*24:ℝ) = (6:ℕ) by norm_num, rpow_natCast, mul_assoc]
  congr 3
  norm_num
  ring

theorem inverse_partition (h : E3_1a) :
    ∀ᶠ n : ℕ in atTop, (normalizedZ n)⁻¹ ≤ (n:ℝ)^4 := by
  filter_upwards [h.eventually (lt_mem_nhds (show (1/2:ℝ) < 1 by norm_num)),
    eventually_ge_atTop 2] with n hn h2
  have hn1 : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hl := log_pos hn1
  have hln : log n ≤ n := (log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hpi := two_le_pi
  rw [lt_div_iff₀ (by positivity)] at hn
  have hE : 0 < (n:ℝ)^2*log n^2 := by positivity
  have hZ : 1 ≤ normalizedZ n * ((n:ℝ)^2*log n^2) := by nlinarith
  have hZ0 : 0 < normalizedZ n := by
    by_contra hc
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hc) hE.le
    linarith
  rw [inv_le_iff_one_le_mul₀ hZ0]
  calc 1 ≤ normalizedZ n * ((n:ℝ)^2*log n^2) := hZ
    _ ≤ normalizedZ n * ((n:ℝ)^2*(n:ℝ)^2) := by gcongr
    _ = _ := by ring

theorem ringTail_tendsto (hc : U3_criticalDisk) (hz : E3_1a) (a b : ℝ) (ha : 0 < a)
    (hab : a < b) : Tendsto (ringTail a b) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hc.2.2.2
  have hf0 := fun p => (hc.1 p).2.2
  have hl : ∀ᶠ n : ℕ in atTop, 2 ≤ log (n:ℝ) :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2
  have hlim := ENNReal.tendsto_ofReal (tail_limit (48*C^2*(b+1)) ha)
  rw [ENNReal.ofReal_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [inverse_partition hz, hl, eventually_ge_atTop 5,
    P70.B_div_tendsto.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with n h1 h2 h3 h4
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hB := B_lower h3 h2
  have hB0 : 0 < B n := (sqrt_pos.mpr hn0).trans_le hB
  have hC0 : 0 < C := (hf0 0).trans_le (hC 0)
  have hb := ha.trans hab
  refine (ringTail_le ha hab hf0 hC (by omega) hB0 ((div_lt_one hn0).mp h4).le h1).trans ?_
  refine ENNReal.ofReal_le_ofReal ?_
  have : sqrt (a*sqrt n) ≤ sqrt (a*B n) := sqrt_le_sqrt (by gcongr)
  have he : exp (-(1/16)*sqrt (a*B n)) ≤ exp (-(1/16)*sqrt (a*sqrt n)) :=
    exp_le_exp.mpr (by linarith)
  exact mul_le_mul_of_nonneg_left he (by positivity)

theorem U3_ringConcentration_of (h1 : CriticalFK.S03.U3_criticalDisk)
    (h2 : CriticalFK.S03.E3_1a) : CriticalFK.S03.U3_ringConcentration :=
  ⟨ringKernel_mass_two, geometric_law,
    ⟨1/16, 12, 1, by norm_num, by norm_num, tail_ennreal⟩,
    ringTail_tendsto h1 h2, ratio_uniform⟩

#print axioms U3_ringConcentration_of
end CriticalFK.P85
