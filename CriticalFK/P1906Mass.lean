import CriticalFK.P1906Rare
import CriticalFK.P1906Cut

/-! P1906: maps with m edges on the scale of n, for m a little larger than n: the mass of the size is of order 1/m, and perimeters outside of a window are rare. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1906
open I01 S03 S48 P659

/-- The scales are close. -/
theorem scale_close : ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, n ≤ m → (m : ℝ) ≤ (1 + 1 / 4) * n → B n ≤ B m ∧ B m ≤ 5 / 4 * B n := by
  filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (5 : ℝ), eventually_ge_atTop 2] with n hl hn m hm hm'
  have hl' : (5 : ℝ) ≤ Real.log n := hl
  have hn0 : (0 : ℝ) < n := by positivity
  have hmn : (n : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have l1 : Real.log n ≤ Real.log m := Real.log_le_log hn0 hmn
  have l2 : Real.log m ≤ Real.log n + 1 / 4 := by
    have h1 : Real.log m ≤ Real.log ((1 + 1 / 4) * n) := Real.log_le_log hm0 hm'
    rw [Real.log_mul (by norm_num) hn0.ne'] at h1
    have h2 := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1 + 1 / 4 by norm_num)
    linarith
  have s1 : √(n : ℝ) ≤ √(m : ℝ) := Real.sqrt_le_sqrt hmn
  have s2 : √(m : ℝ) ≤ 9 / 8 * √(n : ℝ) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hn0.le]; nlinarith
  have hp : 0 < 2 / Real.pi := by positivity
  have s0 := Real.sqrt_nonneg (n : ℝ)
  unfold B
  constructor
  · exact mul_le_mul (mul_le_mul_of_nonneg_left s1 hp.le) l1 (by linarith) (by positivity)
  · calc 2 / Real.pi * √(m : ℝ) * Real.log m ≤ 2 / Real.pi * (9 / 8 * √(n : ℝ)) * (21 / 20 * Real.log n) :=
          mul_le_mul (mul_le_mul_of_nonneg_left s2 hp.le) (by linarith) (by linarith) (by positivity)
      _ = 189 / 160 * (2 / Real.pi * √(n : ℝ) * Real.log n) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg (mul_nonneg hp.le s0) (by linarith))

theorem d_lower' {s u : ℝ} (h1 : 1 / 2 ≤ s) (h2 : s ≤ 2) (h3 : 1/4 ≤ u) (h4 : u ≤ 1) : Real.exp (-16) / 4 ≤ d s u := by
  have hu : 0 < u := by linarith
  rw [P188.d_of_pos hu]
  have a1 : 1 / 4 ≤ s^2/u^2 := by rw [le_div_iff₀ (by positivity)]; nlinarith
  have a2 : Real.exp (-16) ≤ Real.exp (-s^2/u) := by
    refine Real.exp_le_exp.2 ?_
    rw [le_div_iff₀ hu]; nlinarith
  calc _ = 1 / 4 * Real.exp (-16) := by ring
    _ ≤ _ := mul_le_mul a1 a2 (Real.exp_pos _).le (by positivity)

theorem integral_lower' {s : ℝ} (h1 : 1 / 2 ≤ s) (h2 : s ≤ 2) : Real.exp (-32) / 32 ≤ ∫ u in Icc (0:ℝ) 1, d s u * d s (1-u) := by
  have hc := P85.density_continuous (s := s) (by linarith)
  have hi : IntegrableOn (fun u => d s u * d s (1-u)) (Icc 0 1) := hc.continuousOn.integrableOn_compact isCompact_Icc
  have hsub : Icc (1/4 : ℝ) (3/4) ⊆ Icc 0 1 := Icc_subset_Icc (by norm_num) (by norm_num)
  calc _ = ∫ _ in Icc (1/4 : ℝ) (3/4), Real.exp (-32) / 16 := by
        rw [setIntegral_const, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]
        ring
    _ ≤ ∫ u in Icc (1/4 : ℝ) (3/4), d s u * d s (1-u) := by
        refine setIntegral_mono_on (integrableOn_const (by simp)) (hi.mono_set hsub) measurableSet_Icc fun u hu => ?_
        have e : Real.exp (-32) / 16 = Real.exp (-16) / 4 * (Real.exp (-16) / 4) := by
          rw [show (-32 : ℝ) = -16 + -16 by norm_num, Real.exp_add]; ring
        rw [e]
        exact mul_le_mul (d_lower' h1 h2 hu.1 (by linarith [hu.2])) (d_lower' h1 h2 (by linarith [hu.2]) (by linarith [hu.1])) (by positivity) (P188.d_nonneg _ _)
    _ ≤ _ := setIntegral_mono_set hi (.of_forall fun u => mul_nonneg (P188.d_nonneg _ _) (P188.d_nonneg _ _)) hsub.eventuallyLE

theorem disks_lower' : ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n k l : ℕ, N ≤ n → scaleWindow (1 / 2) 2 n k →
    centralWindow k l → ENNReal.ofReal (c / n) ≤ independentDisks k l (volumeConstraint n k l) := by
  have h0 : (0:ℝ) < Real.exp (-32) / 64 := by positivity
  obtain ⟨N, hN⟩ := P1161.constrained.2.2.1 (1 / 2) 2 (by norm_num) (by norm_num) (fun _ => 1)
    P85.one_continuousOn (Real.exp (-32) / 64) h0
  refine ⟨_, h0, max N 1, fun n k l hn hw hc => ?_⟩
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn1
  have hq : IsProbabilityMeasure (independentDisks k l) := (P660.ring_law.2.2.2 k l).2.1
  have h1 := (abs_le.1 (hN n k l ((le_max_left _ _).trans hn) hw hc)).1
  have h2 := integral_lower' hw.1 hw.2
  have h3 : (∫ _, (1:ℝ) ∂constrainedArea n k l) =
      n * (independentDisks k l (volumeConstraint n k l)).toReal := by
    rw [integral_const, smul_eq_mul, mul_one, Measure.real, constrainedArea, Measure.smul_apply,
      Measure.map_apply (measurable_of_countable _) .univ, preimage_univ, constrainedPair,
      Measure.restrict_apply_univ, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  simp only [one_mul] at h1
  rw [h3] at h1
  refine ENNReal.ofReal_le_of_le_toReal ?_
  rw [div_le_iff₀ hn0]
  linarith

/-- The size m is not rare on the scale of n. -/
theorem size_probability' : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, n ≤ m → (m : ℝ) ≤ (1 + 1 / 4) * n →
    1 ≤ C * ((m + 1 : ℕ) : ℝ≥0∞) * pairLaw (unitScale n) {w | w.1 = m} := by
  obtain ⟨c, hc, N, hN⟩ := disks_lower'
  have he : 0 < Real.exp (-3) / 2 := by positivity
  have hB : Tendsto (fun n : ℕ => B (n+1)) atTop atTop := P70.B_tendsto.comp (tendsto_add_atTop_nat 1)
  refine ⟨4 * (ENNReal.ofReal (c * (Real.exp (-3) / 2)))⁻¹,
    ENNReal.mul_ne_top (by simp) (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 (by positivity)).ne'), ?_⟩
  filter_upwards [eventually_ge_atTop N, hB.eventually_ge_atTop 2, hB.eventually P1161.window_lower, (tendsto_add_atTop_nat 1).eventually scale_close]
    with n hn hB2 hw hcl m hm hm'
  have hP : unitScale n = B (n+1) := max_eq_right hB2
  have hP0 : 0 < B (n+1) := by linarith
  have hn0 : (0:ℝ) < (m+1 : ℕ) := by positivity
  obtain ⟨b1, b2⟩ := hcl (m+1) (by omega) (by push_cast; linarith)
  have hB0 : 0 < B (m+1) := by linarith
  rw [hP]
  set P := B (n+1)
  have low : ENNReal.ofReal (c / (m+1 : ℕ)) * ENNReal.ofReal (Real.exp (-3) / 2) ≤
      ∫⁻ x in P594.sizeSet m, palmWeight P x ∂palmSource := by
    rw [P1161.size_mass]
    refine (mul_le_mul_right hw _).trans ?_
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun p => ?_
    by_cases h : (P ≤ p.1 ∧ (p.1:ℝ) ≤ 2*P) ∧ centralWindow p.1 p.2
    · have hk : 0 < p.1 := by exact_mod_cast hP0.trans_le h.1.1
      rw [ite_eq_left h, ite_eq_left ⟨hk, h.2⟩, mul_comm]
      refine mul_le_mul_right (hN (m+1) p.1 p.2 (by omega) ⟨?_, ?_⟩ h.2) _
      · rw [le_div_iff₀ hB0]; linarith [h.1.1]
      · rw [div_le_iff₀ hB0]; linarith [h.1.2]
    · rw [ite_eq_right h, mul_zero]; exact bot_le
  have hs : pairLaw P {w | w.1 = m} = (∫⁻ x, palmWeight P x ∂palmSource)⁻¹ *
      ∫⁻ x in P594.sizeSet m, palmWeight P x ∂palmSource := by
    rw [pairLaw, S15.weightedPrototype, Measure.smul_apply, smul_eq_mul]
    congr 1
    exact withDensity_apply _ (P594.measurableSet_size m)
  have hu : (4:ℝ≥0∞)⁻¹ ≤ (∫⁻ x, palmWeight P x ∂palmSource)⁻¹ :=
    ENNReal.inv_le_inv.2 (P1161.mass_upper (by linarith))
  have hq : ENNReal.ofReal (c * (Real.exp (-3) / 2)) =
      ((m+1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (c / (m+1 : ℕ)) * ENNReal.ofReal (Real.exp (-3) / 2)) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  have hq0 : ENNReal.ofReal (c * (Real.exp (-3) / 2)) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  rw [hs]
  calc (1:ℝ≥0∞) = (4 * 4⁻¹) * ((ENNReal.ofReal (c * (Real.exp (-3) / 2)))⁻¹ *
          ENNReal.ofReal (c * (Real.exp (-3) / 2))) := by
        rw [ENNReal.inv_mul_cancel hq0 ENNReal.ofReal_ne_top,
          ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
    _ = 4 * (ENNReal.ofReal (c * (Real.exp (-3) / 2)))⁻¹ * ((m+1 : ℕ) : ℝ≥0∞) *
          (4⁻¹ * (ENNReal.ofReal (c / (m+1 : ℕ)) * ENNReal.ofReal (Real.exp (-3) / 2))) := by
        nth_rw 2 [hq]
        ring
    _ ≤ _ := mul_le_mul_right (mul_le_mul' hu low) _

theorem weight_out' {m P : ℝ} (hm : 1 < m) (hP : 0 < P) {k : ℕ} (hk : 1 ≤ k) (h : Out m P k) :
    perimeterDensity P k * Real.exp (5 / 8 * (P / k)) ≤ Real.exp (-(3 * m / 8)) * (Real.exp (-(k : ℝ) / (2 * P)) / P) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  rw [perimeterDensity, ite_eq_left ⟨hP, hk⟩, div_mul_eq_mul_div, ← mul_div_assoc (Real.exp _), ← Real.exp_add, ← Real.exp_add]
  refine div_le_div_of_nonneg_right (Real.exp_le_exp.2 ?_) hP.le
  have e : -(k : ℝ) / (2 * P) = -(k / P) / 2 := by field_simp
  have h1 : 0 < (k : ℝ) / P := by positivity
  have h2 : 0 < P / (k : ℝ) := by positivity
  rw [e]
  have h3 : m < k / P ∨ m < P / k := by
    rcases not_and_or.1 h with h | h
    · right
      rw [not_le, lt_inv_comm₀ h1 (by linarith), inv_div] at h; exact h
    · left; exact not_le.1 h
  rcases h3 with h3 | h3 <;> linarith

/-- **Perimeters outside of a window**, for sizes a little larger than n. -/
theorem code_out' : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, n ≤ N → (N : ℝ) ≤ (1 + 1 / 4) * n → ∀ m : ℝ, 1 < m →
    (N : ℝ≥0∞) * mixedCode (B n) {c | c.2.2 ∈ volumeConstraint N c.1.1 c.1.2 ∧ Out m (B n) c.1.1} ≤ C * ENNReal.ofReal (Real.exp (-(3 * m / 8))) := by
  obtain ⟨K, hK, h⟩ := volume_bound
  obtain ⟨N0, h⟩ := eventually_atTop.1 h
  have he : 0 < Real.exp (-3) / 2 := by positivity
  refine ⟨(ENNReal.ofReal (Real.exp (-3) / 2))⁻¹ * (ENNReal.ofReal K * (3 * 2)),
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 he).ne') (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (by simp) (by simp))), ?_⟩
  filter_upwards [eventually_ge_atTop N0, P70.B_tendsto.eventually_ge_atTop 1, P70.B_tendsto.eventually P1161.window_lower, eventually_ge_atTop 1, scale_close] with n hnn hB hw hn hcl N hN hN' m hm
  have hNN : N0 ≤ N := hnn.trans hN
  have hP : 0 < B n := by linarith
  have hn0 : (0 : ℝ) < N := by exact_mod_cast hn.trans hN
  obtain ⟨-, b2⟩ := hcl N hN hN'
  have scal : ∀ k : ℕ, 0 < k → B N / k / 2 ≤ 5 / 8 * (B n / k) := fun k hk => by
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    have h1 := div_le_div_of_nonneg_right b2 hk0.le
    calc B N / k / 2 ≤ 5 / 4 * B n / k / 2 := by linarith
      _ = _ := by ring
  set P := B n
  rw [mixedCode, S09.normalizedFinite, Measure.smul_apply, smul_eq_mul, mul_left_comm, mul_assoc]
  refine mul_le_mul' (ENNReal.inv_le_inv.2 (hw.trans ?_)) ?_
  · rw [Measure.sum_apply _ .univ]
    refine ENNReal.tsum_le_tsum fun p => ?_
    split_ifs with h1 h2 h2
    · have := P660.ring_prob p.1 p.2
      rw [Measure.smul_apply, Measure.map_apply .of_discrete .univ, preimage_univ, measure_univ, smul_eq_mul, mul_one]
    · exact absurd ⟨by exact_mod_cast hP.trans_le h1.1.1, h1.2⟩ h2
    · exact zero_le
    · exact zero_le
  rw [Measure.sum_apply _ .of_discrete, ← ENNReal.tsum_mul_left]
  calc _ ≤ ∑' p : ℕ × ℕ, ENNReal.ofReal K * (ENNReal.ofReal (Real.exp (-(3 * m / 8))) * ENNReal.ofReal (Real.exp (-(p.1 : ℝ) / (2 * P)) / P)) *
        ENNReal.ofReal (ringKernel p.1 p.2) := by
        refine ENNReal.tsum_le_tsum fun p => ?_
        split_ifs with hp
        swap
        · simp
        rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply .of_discrete .of_discrete]
        by_cases ho : Out m P p.1
        swap
        · rw [show (Sigma.mk p : _ → P191.CutCode) ⁻¹' {c | c.2.2 ∈ volumeConstraint N c.1.1 c.1.2 ∧ Out m P c.1.1} = ∅ from
            eq_empty_of_forall_notMem fun q hq => ho hq.2, measure_empty, mul_zero, mul_zero]
          exact zero_le
        have h1 := fill_mass N p.1 p.2 (c := K * Real.exp (5 / 8 * (P / p.1)) / N) fun j => by
          rw [le_div_iff₀ hn0, mul_comm]; exact (h N hNN p.1 hp.1 j).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (scal p.1 hp.1)) hK.le)
        have h2 := weight_out' hm hP hp.1 ho
        have hr : 0 ≤ ringKernel p.1 p.2 := by unfold ringKernel; positivity
        refine (mul_le_mul_right (mul_le_mul_right ((measure_mono fun q hq => hq.1).trans h1) _) _).trans ?_
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by have := P659.density_nonneg P p.1; positivity), ← ENNReal.ofReal_mul hn0.le,
          ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul hK.le, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc _ = K * (perimeterDensity P p.1 * Real.exp (5 / 8 * (P / p.1))) * ringKernel p.1 p.2 := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hK.le) hr
    _ = ENNReal.ofReal K * ENNReal.ofReal (Real.exp (-(3 * m / 8))) * ((∑' k : ℕ, ENNReal.ofReal (Real.exp (-(k : ℝ) / (2 * P)) / P)) * 2) := by
        rw [ENNReal.tsum_prod']
        simp_rw [ENNReal.tsum_mul_left, P659.ring_mass]
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
        ring
    _ ≤ ENNReal.ofReal K * ENNReal.ofReal (Real.exp (-(3 * m / 8))) * (3 * 2) := mul_le_mul_right (mul_le_mul_left (geometric hB) 2) _
    _ = _ := by ring

end CriticalFK.P1906
#print axioms CriticalFK.P1906.code_out'
#print axioms CriticalFK.P1906.size_probability'
