import CriticalFK.P1311Estimate
import CriticalFK.P1361
import CriticalFK.P1161
import CriticalFK.P534Plan

/-! P1909: `P534.Gap4`, balanced slices for the maps with exactly n+1 edges. At a fixed size the Palm weight is at most a power of the size, and
so is the inverse of the normalization; the event `P1311.MapBad` has a mass smaller than every power. No window of perimeters is needed. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P1909
open S03 ST1 I01 P1311

/-- The Palm weight is at most a power of the size. -/
theorem weight_bound : ∃ K : ℝ, 0 < K ∧ ∀ P : ℝ, 1 ≤ P → ∀ x : PalmSample,
    palmWeight P x ≤ ENNReal.ofReal (K * ((x.1 : ℝ) + 1) ^ 4 * (normalizedZ (x.1 + 1) / (4 * (x.1 + 1)))) := by
  obtain ⟨c, hc, hf⟩ := f_lower
  refine ⟨5 ^ 4 / c ^ 2, by positivity, fun P hP x => ?_⟩
  have hP0 : 0 < P := by linarith
  have hZ := P659.normalizedZ_pos (Nat.succ_pos x.1)
  have hN : (0 : ℝ) < (x.1 : ℝ) + 1 := by positivity
  have hp := P85.perimeter_le (representative (markedLoop x).map) (markedLoop x).loop
  have hb : (palmBlue x : ℝ) + palmRed x ≤ 4 * ((x.1 : ℝ) + 1) := by
    have h1 : palmBlue x + palmRed x ≤ 4 * (x.1 + 1) := hp.trans (by simp only [ST4.size, PNat.mk_coe]; omega)
    exact_mod_cast h1
  have low : ∀ a : ℕ, (a : ℝ) ≤ 4 * ((x.1 : ℝ) + 1) → c / (5 * ((x.1 : ℝ) + 1)) ^ 2 ≤ f a := fun a ha => by
    refine le_trans (div_le_div_of_nonneg_left hc.le (by positivity) ?_) (hf a)
    exact pow_le_pow_left₀ (by positivity) (by linarith [(Nat.cast_nonneg x.1 : (0 : ℝ) ≤ x.1)]) 2
  unfold palmWeight
  split_ifs
  · refine ENNReal.ofReal_le_ofReal ?_
    have h1 := low (palmBlue x) (by linarith [(Nat.cast_nonneg (palmRed x) : (0 : ℝ) ≤ palmRed x)])
    have h2 := low (palmRed x) (by linarith [(Nat.cast_nonneg (palmBlue x) : (0 : ℝ) ≤ palmBlue x)])
    have h0 : 0 < c / (5 * ((x.1 : ℝ) + 1)) ^ 2 := by positivity
    have h3 := mul_le_mul h1 h2 h0.le (h0.le.trans h1)
    have h4 : perimeterDensity P (palmBlue x) ≤ 1 := by
      refine (P659.density_bound hP0 _).trans ((div_le_one hP0).2 (le_trans (Real.exp_le_one_iff.2 ?_) hP))
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (Nat.cast_nonneg _)) hP0.le
    have h5 : 0 ≤ normalizedZ (x.1 + 1) / (4 * (x.1 + 1)) := by positivity
    calc _ = perimeterDensity P (palmBlue x) * (normalizedZ (x.1 + 1) / (4 * (x.1 + 1))) / (f (palmBlue x) * f (palmRed x)) := by
          rw [mul_div_assoc', div_div]; ring_nf
      _ ≤ 1 * (normalizedZ (x.1 + 1) / (4 * (x.1 + 1))) / ((c / (5 * ((x.1 : ℝ) + 1)) ^ 2) * (c / (5 * ((x.1 : ℝ) + 1)) ^ 2)) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right h4 h5) (by positivity) h3
      _ = _ := by field_simp
  · exact zero_le

/-- The weighted mass of the bad maps of one size. -/
theorem size_mass : ∃ K : ℝ, 0 < K ∧ ∀ P : ℝ, 1 ≤ P → ∀ (n : ℕ) (d : ℝ), 0 ≤ d →
    palmSource.withDensity (palmWeight P) ({x | MapBad d x.2.1.1.1} ∩ P594.sizeSet n) ≤
      ENNReal.ofReal (K * ((n : ℝ) + 1) ^ 9 * err d (n + 1)) := by
  obtain ⟨C, hC⟩ := P494.disk_bounds.2.2.2
  obtain ⟨K, hK, hw⟩ := weight_bound
  refine ⟨K * (864 * (C ^ 2 + 1)), by positivity, fun P hP n d hd => ?_⟩
  have hZ := P659.normalizedZ_pos (Nat.succ_pos n)
  have hS := mapBad_measurable d
  have h4 : 0 < err d (n + 1) := Real.exp_pos _
  rw [← Measure.restrict_apply hS, restrict_withDensity (P594.measurableSet_size n), P594.palmSource_restrict, withDensity_apply _ hS,
    ← lintegral_indicator hS]
  refine (lintegral_map_le _ (P191.measurable_sigma_in n).aemeasurable).trans ?_
  calc _ ≤ ∫⁻ z, {z : FiniteSample n × Flag (ST4.size n) | MapBad d z.1.1.1}.indicator
          (fun _ => ENNReal.ofReal (K * ((n : ℝ) + 1) ^ 4 * (normalizedZ (n + 1) / (4 * (n + 1))))) z ∂((finiteLaw n).prod Measure.count) := by
        refine lintegral_mono fun z => ?_
        by_cases hz : MapBad d z.1.1.1
        · rw [indicator_of_mem (show z ∈ {z : FiniteSample n × Flag (ST4.size n) | MapBad d z.1.1.1} from hz),
            indicator_of_mem (show (⟨n, z⟩ : PalmSample) ∈ {x : PalmSample | MapBad d x.2.1.1.1} from hz)]
          exact hw P hP ⟨n, z⟩
        · rw [indicator_of_notMem (show (⟨n, z⟩ : PalmSample) ∉ {x : PalmSample | MapBad d x.2.1.1.1} from hz)]; exact zero_le
    _ ≤ ENNReal.ofReal (K * ((n : ℝ) + 1) ^ 4 * (normalizedZ (n + 1) / (4 * (n + 1)))) *
          ENNReal.ofReal (4 * (n + 1) * (864 * C ^ 2 * (n + 1) ^ 5 * err d (n + 1) / normalizedZ (n + 1))) :=
        (lintegral_indicator_const_le _ _).trans (mul_le_mul' le_rfl (slice_mass hC n hd))
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc _ = K * (864 * C ^ 2) * ((n : ℝ) + 1) ^ 9 * err d (n + 1) := by field_simp
          _ ≤ _ := by gcongr; linarith

/-- In the exact law the bad event is smaller than every power. -/
theorem exact_bad {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => exactPalmLaw n (unitScale n) {x | MapBad (ε * unitScale n) x.2.1.1.1}) atTop (𝓝 0) := by
  obtain ⟨C, hC, h1⟩ := P1161.size_probability
  obtain ⟨c, hc, h2⟩ := mass_lower
  obtain ⟨K, hK, h3⟩ := size_mass
  have hB : Tendsto (fun n : ℕ => B (n+1)) atTop atTop := P70.B_tendsto.comp (tendsto_add_atTop_nat 1)
  have hU : Tendsto unitScale atTop atTop := tendsto_atTop_mono (fun n => le_max_right _ _) hB
  have hn1 : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  set a := ε ^ 2 / Real.pi ^ 2 with ha
  have ha0 : 0 < a := by positivity
  have hr : Tendsto (fun n : ℕ => C * ((ENNReal.ofReal c)⁻¹ * ENNReal.ofReal (K * (((n : ℝ) + 1) ^ 15 *
      Real.exp (-(a * Real.log ((n : ℝ) + 1) ^ 2)))))) atTop (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal (((rate_tendsto ha0).comp hn1).const_mul K)
    rw [mul_zero, ENNReal.ofReal_zero] at h
    have h' := ENNReal.Tendsto.const_mul (a := (ENNReal.ofReal c)⁻¹) h (.inr (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hc).ne'))
    rw [mul_zero] at h'
    have h'' := ENNReal.Tendsto.const_mul (a := C) h' (.inr hC)
    rw [mul_zero] at h''
    exact h''
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hr (.of_forall fun _ => zero_le) ?_
  filter_upwards [h1, hU.eventually h2, hB.eventually_ge_atTop 2] with n h1 h2 hB2
  have hP : unitScale n = B (n+1) := max_eq_right hB2
  have hP1 : 1 ≤ unitScale n := by rw [hP]; linarith
  have hP0 : 0 < unitScale n := by linarith
  set P := unitScale n with hPd
  set S := {x : PalmSample | MapBad (ε * P) x.2.1.1.1} with hS
  have p1 : IsProbabilityMeasure (pairLaw P) := P659.pairLaw_probability P660.ring_law hP0
  have hz : pairLaw P (P594.sizeSet n) ≠ 0 := fun h0 => by
    change 1 ≤ C * _ * pairLaw P (P594.sizeSet n) at h1
    rw [h0, mul_zero] at h1; exact absurd h1 (by simp)
  have ht := measure_ne_top (pairLaw P) (P594.sizeSet n)
  have e1 : (pairLaw P (P594.sizeSet n))⁻¹ ≤ C * ((n + 1 : ℕ) : ℝ≥0∞) := by
    calc (pairLaw P (P594.sizeSet n))⁻¹ = 1 * (pairLaw P (P594.sizeSet n))⁻¹ := (one_mul _).symm
      _ ≤ C * ((n + 1 : ℕ) : ℝ≥0∞) * pairLaw P (P594.sizeSet n) * (pairLaw P (P594.sizeSet n))⁻¹ := mul_le_mul_left h1 _
      _ = _ := by rw [mul_assoc, ENNReal.mul_inv_cancel hz ht, mul_one]
  have e2 : pairLaw P (S ∩ P594.sizeSet n) ≤ (ENNReal.ofReal c)⁻¹ * ENNReal.ofReal (K * ((n : ℝ) + 1) ^ 9 * err (ε * P) (n + 1)) := by
    rw [pairLaw, S15.weightedPrototype, Measure.smul_apply, smul_eq_mul]
    exact mul_le_mul' (ENNReal.inv_le_inv.2 h2) (h3 P hP1 n _ (by positivity))
  have e3 : err (ε * P) (n + 1) = Real.exp (-(a * Real.log ((n : ℝ) + 1) ^ 2)) := by
    unfold err
    congr 2
    rw [hP, B, ha]
    push_cast
    have hs : Real.sqrt ((n : ℝ) + 1) ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (by positivity)
    rw [mul_pow, mul_pow, mul_pow, hs]
    field_simp
    ring
  rw [P594.exact_eq hz ht, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply' (P594.measurableSet_size n)]
  calc _ ≤ C * ((n + 1 : ℕ) : ℝ≥0∞) * ((ENNReal.ofReal c)⁻¹ * ENNReal.ofReal (K * ((n : ℝ) + 1) ^ 9 * err (ε * P) (n + 1))) := mul_le_mul' e1 e2
    _ = C * ((ENNReal.ofReal c)⁻¹ * (ENNReal.ofReal ((n : ℝ) + 1) * ENNReal.ofReal (K * ((n : ℝ) + 1) ^ 9 * err (ε * P) (n + 1)))) := by
        rw [show ((n + 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((n : ℝ) + 1) by rw [← ENNReal.ofReal_natCast]; push_cast; rfl]
        ring
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (by positivity), e3]
        refine mul_le_mul' le_rfl (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_))
        have h5 : ((n : ℝ) + 1) ^ 10 ≤ ((n : ℝ) + 1) ^ 15 := pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) (by norm_num)
        calc _ = K * (((n : ℝ) + 1) ^ 10 * Real.exp (-(a * Real.log ((n : ℝ) + 1) ^ 2))) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le) hK.le

/-- The marked flag starts at a corner of the primal map. -/
theorem start_bit (n : ℕ) (P : ℝ) : ∀ᵐ x ∂exactPalmLaw n P, x.2.2.2 = false := by
  apply Measure.ae_smul_measure
  apply (ae_withDensity_iff (P659.palmWeight_measurable P)).mpr
  exact Eventually.of_forall fun x hx => (P659.weight_support hx).1

/-- All slices of all rings at once. -/
theorem sliced_all {ε P : ℝ} (hd : 0 < ε * P) {x : PalmSample} (h0 : x.2.2.2 = false) (h : ¬ MapBad (ε / 2 * P) x.2.1.1.1) :
    ∀ o, Sliced ε P x o
  | none => sliced_central h0 (by rwa [mul_div_right_comm])
  | some b => sliced_caller h0 hd (fun h5 => h (h5.mono (by nlinarith))) b

/-- **Short pieces for exact sizes.** -/
theorem Gap4_of : CriticalFK.P534.Gap4 := by
  intro ε hε
  filter_upwards [(exact_bad (half_pos hε)).eventually (ge_mem_nhds (ENNReal.ofReal_pos.2 hε))] with n hn
  have hP : 0 < unitScale n := lt_of_lt_of_le two_pos (le_max_left _ _)
  refine (measure_mono_ae ?_).trans hn
  filter_upwards [start_bit n (unitScale n)] with x h0 hx
  by_contra h
  exact hx ⟨ε, hε, le_rfl, fun o _ => sliced_all (mul_pos hε hP) h0 h o⟩

end CriticalFK.P1909
#print axioms CriticalFK.P1909.Gap4_of
#check (CriticalFK.P1909.Gap4_of : CriticalFK.P534.Gap4)
