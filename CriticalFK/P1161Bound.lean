import CriticalFK.P1161Size
import CriticalFK.P70Units

/-! P1161: numbers. The mass of the mixed pair is at most 4, the mass of the maps with
n edges is at least of order 1/n. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P1161
open S03 I01

theorem density_total {P : ℝ} (hP : 1 ≤ P) :
    ∑' k, ENNReal.ofReal (perimeterDensity P k) ≤ 2 := by
  have h0 : 0 < P := by linarith
  have hx : Real.exp (-1/P) < 1 := by
    rw [Real.exp_lt_one_iff]; exact div_neg_of_neg_of_pos (by norm_num) h0
  have hs : HasSum (fun k : ℕ => Real.exp (-(k:ℝ)/P)/P) ((1 - Real.exp (-1/P))⁻¹ / P) := by
    refine ((hasSum_geometric_of_lt_one (Real.exp_pos _).le hx).div_const P).congr_fun fun k => ?_
    rw [← Real.exp_nat_mul]
    congr 2
    ring
  rw [← ENNReal.ofReal_tsum_of_nonneg (P659.density_nonneg P) (P659.density_summable h0)]
  refine (ENNReal.ofReal_le_ofReal (q := 2) ?_).trans (by norm_num)
  refine ((P659.density_summable h0).tsum_le_tsum (P659.density_bound h0) hs.summable).trans ?_
  rw [hs.tsum_eq]
  have h1 : Real.exp (-1/P) * (1 + 1/P) ≤ 1 := by
    have h2 := Real.add_one_le_exp (1/P)
    calc _ ≤ Real.exp (-1/P) * Real.exp (1/P) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, show -1/P + 1/P = 0 by ring, Real.exp_zero]
  have h3 : 0 < 1 - Real.exp (-1/P) := by linarith
  rw [div_le_iff₀ h0, inv_le_iff_one_le_mul₀ h3]
  have h4 : Real.exp (-1/P) * (P + 1) ≤ P := by
    calc _ = Real.exp (-1/P) * (1 + 1/P) * P := by field_simp
      _ ≤ 1 * P := mul_le_mul_of_nonneg_right h1 h0.le
      _ = P := one_mul P
  nlinarith

theorem mass_upper {P : ℝ} (hP : 1 ≤ P) : ∫⁻ x, palmWeight P x ∂palmSource ≤ 4 := by
  rw [P659.palmWeight_mass P660.ring_law, P659.codeIntensity_mass P660.ring_law]
  calc _ ≤ ∑' p : ℕ × ℕ, ENNReal.ofReal (perimeterDensity P p.1) * ENNReal.ofReal (ringKernel p.1 p.2) := by
        refine ENNReal.tsum_le_tsum fun p => ?_
        split_ifs
        · rw [ENNReal.ofReal_mul (P659.density_nonneg P _)]
        · exact bot_le
    _ = (∑' k, ENNReal.ofReal (perimeterDensity P k)) * 2 := by
        rw [ENNReal.tsum_prod']
        simp_rw [ENNReal.tsum_mul_left, P659.ring_mass]
        rw [ENNReal.tsum_mul_right]
    _ ≤ 2 * 2 := mul_le_mul_left (density_total hP) 2
    _ = 4 := by norm_num

theorem d_lower {s u : ℝ} (h1 : 1 ≤ s) (h2 : s ≤ 2) (h3 : 1/4 ≤ u) (h4 : u ≤ 1) :
    Real.exp (-16) ≤ d s u := by
  have hu : 0 < u := by linarith
  rw [P188.d_of_pos hu]
  have a1 : 1 ≤ s^2/u^2 := by rw [one_le_div (by positivity)]; nlinarith
  have a2 : Real.exp (-16) ≤ Real.exp (-s^2/u) := by
    refine Real.exp_le_exp.2 ?_
    rw [le_div_iff₀ hu]; nlinarith
  calc _ = 1 * Real.exp (-16) := (one_mul _).symm
    _ ≤ _ := mul_le_mul a1 a2 (Real.exp_pos _).le (by positivity)

theorem integral_lower {s : ℝ} (h1 : 1 ≤ s) (h2 : s ≤ 2) :
    Real.exp (-32) / 2 ≤ ∫ u in Icc (0:ℝ) 1, d s u * d s (1-u) := by
  have hc := P85.density_continuous (s := s) (by linarith)
  have hi : IntegrableOn (fun u => d s u * d s (1-u)) (Icc 0 1) :=
    hc.continuousOn.integrableOn_compact isCompact_Icc
  have hsub : Icc (1/4 : ℝ) (3/4) ⊆ Icc 0 1 := Icc_subset_Icc (by norm_num) (by norm_num)
  calc _ = ∫ _ in Icc (1/4 : ℝ) (3/4), Real.exp (-32) := by
        rw [setIntegral_const, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num),
          smul_eq_mul]
        ring
    _ ≤ ∫ u in Icc (1/4 : ℝ) (3/4), d s u * d s (1-u) := by
        refine setIntegral_mono_on (integrableOn_const (by simp)) (hi.mono_set hsub)
          measurableSet_Icc fun u hu => ?_
        rw [show (-32 : ℝ) = -16 + -16 by norm_num, Real.exp_add]
        exact mul_le_mul (d_lower h1 h2 hu.1 (by linarith [hu.2]))
          (d_lower h1 h2 (by linarith [hu.2]) (by linarith [hu.1])) (Real.exp_pos _).le
          (P188.d_nonneg _ _)
    _ ≤ _ := setIntegral_mono_set hi
        (.of_forall fun u => mul_nonneg (P188.d_nonneg _ _) (P188.d_nonneg _ _))
        hsub.eventuallyLE

/-- Two critical disks and the central ring fill a sphere of n edges with probability at
least c/n, uniformly for perimeters between B(n) and 2 B(n). -/
theorem disks_lower : ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n k l : ℕ, N ≤ n → scaleWindow 1 2 n k →
    centralWindow k l → ENNReal.ofReal (c / n) ≤ independentDisks k l (volumeConstraint n k l) := by
  have h0 : (0:ℝ) < Real.exp (-32) / 4 := by positivity
  obtain ⟨N, hN⟩ := constrained.2.2.1 1 2 one_pos (by norm_num) (fun _ => 1)
    P85.one_continuousOn (Real.exp (-32) / 4) h0
  refine ⟨_, h0, max N 1, fun n k l hn hw hc => ?_⟩
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn1
  have hq : IsProbabilityMeasure (independentDisks k l) := (P660.ring_law.2.2.2 k l).2.1
  have h1 := (abs_le.1 (hN n k l ((le_max_left _ _).trans hn) hw hc)).1
  have h2 := integral_lower hw.1 hw.2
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

/-- The perimeters between P and 2P carry mass of order one. -/
theorem window_lower : ∀ᶠ P : ℝ in atTop, ENNReal.ofReal (Real.exp (-3) / 2) ≤
    ∑' p : ℕ × ℕ, if (P ≤ p.1 ∧ (p.1:ℝ) ≤ 2*P) ∧ centralWindow p.1 p.2 then
      ENNReal.ofReal (perimeterDensity P p.1 * ringKernel p.1 p.2) else 0 := by
  obtain ⟨K, hK⟩ := eventually_atTop.1 (P660.far_tendsto.eventually (ge_mem_nhds zero_lt_one))
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop (K : ℝ)] with P h2 hPK
  have hP : 0 < P := by linarith
  rw [ENNReal.tsum_prod']
  set S := Finset.Icc ⌈P⌉₊ ⌊2 * P⌋₊ with hS
  have one : ∀ k ∈ S, ENNReal.ofReal (Real.exp (-3) / P) ≤ ∑' l : ℕ,
      if (P ≤ k ∧ (k:ℝ) ≤ 2*P) ∧ centralWindow k l then
        ENNReal.ofReal (perimeterDensity P k * ringKernel k l) else 0 := by
    intro k hk
    obtain ⟨h3, h4⟩ := Finset.mem_Icc.1 hk
    have h5 : P ≤ k := Nat.ceil_le.1 h3
    have h6 : (k : ℝ) ≤ 2 * P := (Nat.le_floor_iff (by linarith)).1 h4
    have hk0 : (0 : ℝ) < k := by linarith
    have hk1 : 0 < k := by exact_mod_cast hk0
    have hd : Real.exp (-3) / P ≤ perimeterDensity P k := by
      rw [perimeterDensity, ite_eq_left ⟨hP, hk1⟩]
      refine div_le_div_of_nonneg_right (Real.exp_le_exp.2 ?_) hP.le
      have h7 : (k : ℝ) / P ≤ 2 := by rw [div_le_iff₀ hP]; exact h6
      have h8 : P / (k : ℝ) ≤ 1 := by rw [div_le_iff₀ hk0]; linarith
      linarith
    calc _ ≤ ENNReal.ofReal (perimeterDensity P k) *
          ∑' l, if centralWindow k l then ENNReal.ofReal (ringKernel k l) else 0 :=
          (mul_one _).symm.trans_le (mul_le_mul' (ENNReal.ofReal_le_ofReal hd)
            (P1311.window_mass (hK k (by exact_mod_cast hPK.trans h5))))
      _ = _ := by
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun l => ?_
          by_cases hc : centralWindow k l
          · rw [ite_eq_left hc, ite_eq_left ⟨⟨h5, h6⟩, hc⟩,
              ENNReal.ofReal_mul (P659.density_nonneg P k)]
          · rw [ite_eq_right hc, ite_eq_right (fun h => hc h.2), mul_zero]
  refine le_trans ?_ ((Finset.sum_le_sum one).trans (ENNReal.sum_le_tsum S))
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hc : P / 2 ≤ (S.card : ℝ) := by
    have h3 : (⌈P⌉₊ : ℝ) < P + 1 := Nat.ceil_lt_add_one hP.le
    have h4 : 2 * P < ⌊2 * P⌋₊ + 1 := Nat.lt_floor_add_one _
    have h5 : ⌈P⌉₊ ≤ ⌊2 * P⌋₊ + 1 := by
      have : (⌈P⌉₊ : ℝ) < ⌊2 * P⌋₊ + 1 := by linarith
      exact_mod_cast this.le
    rw [hS, Nat.card_Icc, Nat.cast_sub h5]; push_cast; linarith
  calc Real.exp (-3) / 2 = P / 2 * (Real.exp (-3) / P) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)

theorem size_probability : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ᶠ n : ℕ in atTop,
    1 ≤ C * ((n + 1 : ℕ) : ℝ≥0∞) * pairLaw (unitScale n) {w | w.1 = n} := by
  obtain ⟨c, hc, N, hN⟩ := disks_lower
  have he : 0 < Real.exp (-3) / 2 := by positivity
  have hB : Tendsto (fun n : ℕ => B (n+1)) atTop atTop := P70.B_tendsto.comp (tendsto_add_atTop_nat 1)
  refine ⟨4 * (ENNReal.ofReal (c * (Real.exp (-3) / 2)))⁻¹,
    ENNReal.mul_ne_top (by simp) (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 (by positivity)).ne'), ?_⟩
  filter_upwards [eventually_ge_atTop N, hB.eventually_ge_atTop 2, hB.eventually window_lower]
    with n hn hB2 hw
  have hP : unitScale n = B (n+1) := max_eq_right hB2
  have hP0 : 0 < B (n+1) := by linarith
  have hn0 : (0:ℝ) < (n+1 : ℕ) := by positivity
  rw [hP]
  set P := B (n+1)
  have low : ENNReal.ofReal (c / (n+1 : ℕ)) * ENNReal.ofReal (Real.exp (-3) / 2) ≤
      ∫⁻ x in P594.sizeSet n, palmWeight P x ∂palmSource := by
    rw [size_mass]
    refine (mul_le_mul_right hw _).trans ?_
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun p => ?_
    by_cases h : (P ≤ p.1 ∧ (p.1:ℝ) ≤ 2*P) ∧ centralWindow p.1 p.2
    · have hk : 0 < p.1 := by exact_mod_cast hP0.trans_le h.1.1
      rw [ite_eq_left h, ite_eq_left ⟨hk, h.2⟩, mul_comm]
      refine mul_le_mul_right (hN (n+1) p.1 p.2 (by omega) ⟨?_, ?_⟩ h.2) _
      · rw [le_div_iff₀ hP0, one_mul]; exact h.1.1
      · rw [div_le_iff₀ hP0]; exact h.1.2
    · rw [ite_eq_right h, mul_zero]; exact bot_le
  have hs : pairLaw P {w | w.1 = n} = (∫⁻ x, palmWeight P x ∂palmSource)⁻¹ *
      ∫⁻ x in P594.sizeSet n, palmWeight P x ∂palmSource := by
    rw [pairLaw, S15.weightedPrototype, Measure.smul_apply, smul_eq_mul]
    congr 1
    exact withDensity_apply _ (P594.measurableSet_size n)
  have hu : (4:ℝ≥0∞)⁻¹ ≤ (∫⁻ x, palmWeight P x ∂palmSource)⁻¹ :=
    ENNReal.inv_le_inv.2 (mass_upper (by linarith))
  have hq : ENNReal.ofReal (c * (Real.exp (-3) / 2)) =
      ((n+1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (c / (n+1 : ℕ)) * ENNReal.ofReal (Real.exp (-3) / 2)) := by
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
    _ = 4 * (ENNReal.ofReal (c * (Real.exp (-3) / 2)))⁻¹ * ((n+1 : ℕ) : ℝ≥0∞) *
          (4⁻¹ * (ENNReal.ofReal (c / (n+1 : ℕ)) * ENNReal.ofReal (Real.exp (-3) / 2))) := by
        nth_rw 2 [hq]
        ring
    _ ≤ _ := mul_le_mul_right (mul_le_mul' hu low) _

end CriticalFK.P1161
