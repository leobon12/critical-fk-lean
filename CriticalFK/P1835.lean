import CriticalFK.P1835Count
import CriticalFK.P1830Plan
import CriticalFK.P1161Bound
import CriticalFK.P1361

/-! P1835: `P1830.Gap2`. With probability tending to one no large loop of the finite map is off the central window. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P1835
open S03 ST1 I01

theorem rate {A c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) (m : ℕ) :
    Tendsto (fun P : ℝ => ENNReal.ofReal (A * (P ^ m * Real.exp (-c * √(ε * P))))) atTop (𝓝 0) := by
  have hb : 0 < c * √ε := mul_pos hc (Real.sqrt_pos.2 hε)
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (2 * m)).comp (Real.tendsto_sqrt_atTop.const_mul_atTop hb)
  have h2 := (h1.const_mul (((c * √ε) ^ (2 * m))⁻¹)).const_mul A
  rw [mul_zero, mul_zero] at h2
  rw [← ENNReal.ofReal_zero]
  refine ENNReal.tendsto_ofReal (h2.congr' ?_)
  filter_upwards [eventually_ge_atTop 0] with P hP
  simp only [Function.comp]
  have h3 : (c * √ε) ^ (2 * m) ≠ 0 := (pow_pos hb _).ne'
  have h4 : √P ^ (2 * m) = P ^ m := by rw [pow_mul, Real.sq_sqrt hP]
  have h5 : -c * √(ε * P) = -(c * √ε * √P) := by rw [Real.sqrt_mul hε.le]; ring
  rw [mul_pow (c * √ε), h4, h5, mul_assoc ((c * √ε) ^ (2 * m)), inv_mul_cancel_left₀ h3]

/-- One size, for the law of random size. -/
theorem pair_slice : ∃ A c : ℝ, 0 < A ∧ 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ P : ℝ in atTop, ∀ k : ℕ,
    pairLaw P (P594.sizeSet k ∩ {x | MapOff (ε * P) x.2.1.1.1}) ≤ ENNReal.ofReal (A * ((k : ℝ) + 1) ^ 6 * Real.exp (-c * √(ε * P))) := by
  obtain ⟨A, c, K, hA, hc, h⟩ := slice_mass
  obtain ⟨b, hb, hm⟩ := P1311.mass_lower
  refine ⟨b⁻¹ * A, c, by positivity, hc, fun ε hε => ?_⟩
  filter_upwards [hm, eventually_ge_atTop 1, (tendsto_id.const_mul_atTop hε).eventually_ge_atTop (K : ℝ)] with P h1 h2 h3 k
  have hs := mapOff_measurable (ε * P)
  have hn := P594.measurableSet_size k
  rw [pairLaw, S15.weightedPrototype, Measure.smul_apply, smul_eq_mul, withDensity_apply _ (hn.inter hs), inter_comm,
    ← Measure.restrict_restrict hs, ← lintegral_indicator hs, mul_assoc, mul_assoc, ENNReal.ofReal_mul (inv_pos.2 hb).le,
    ENNReal.ofReal_inv_of_pos hb, ← mul_assoc A]
  exact mul_le_mul' (ENNReal.inv_le_inv.2 h1) (h P (ε * P) k h2 h3 (by positivity))

theorem free_tendsto {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun P : ℝ => pairLaw P {x | MapOff (ε * P) x.2.1.1.1}) atTop (𝓝 0) := by
  obtain ⟨A, c, hA, hc, h⟩ := pair_slice
  refine ENNReal.tendsto_nhds_zero.2 fun η hη => ?_
  have hη2 : 0 < η / 2 := ENNReal.half_pos hη.ne'
  obtain ⟨R, hR, hloc⟩ := P1361.Gap1_of (η / 2) hη2
  filter_upwards [hloc, h ε hε, ENNReal.tendsto_nhds_zero.1 (rate (A := A) hc hε 21) _ hη2,
    eventually_ge_atTop (Real.exp 1), eventually_ge_atTop R] with P h1 h2 h3 hP hPR
  have hP1 : 1 ≤ P := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hP
  have hP0 : 0 < P := by linarith
  have hL : 1 ≤ Real.log P := by rw [Real.le_log_iff_exp_le hP0]; exact hP
  have hcut : P1177.areaCutoff R P ≤ P ^ 3 := by
    refine (div_le_self (by positivity) (by nlinarith)).trans ?_
    calc R * P ^ 2 ≤ P * P ^ 2 := by gcongr
      _ = _ := by ring
  set N := ⌊P ^ 3⌋₊
  have hN : (N : ℝ) ≤ P ^ 3 := Nat.floor_le (by positivity)
  have hincl : {x : PalmSample | MapOff (ε * P) x.2.1.1.1} ⊆ {x | ¬ P1177.Localized R P x} ∪
      ⋃ k ∈ Finset.range N, (P594.sizeSet k ∩ {x | MapOff (ε * P) x.2.1.1.1}) := by
    intro x hx
    by_cases hl : P1177.Localized R P x
    · refine Or.inr (mem_iUnion₂.2 ⟨x.1, Finset.mem_range.2 ?_, rfl, hx⟩)
      exact Nat.le_floor (hl.1.trans hcut)
    · exact Or.inl hl
  refine (measure_mono hincl).trans ((measure_union_le _ _).trans ?_)
  rw [← ENNReal.add_halves η]
  refine add_le_add h1 (le_trans ?_ h3)
  refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum (g := fun _ =>
    ENNReal.ofReal (A * (P ^ 3) ^ 6 * Real.exp (-c * √(ε * P)))) fun k hk => (h2 k).trans ?_).trans ?_)
  · have : (k : ℝ) + 1 ≤ P ^ 3 := le_trans (by exact_mod_cast Finset.mem_range.1 hk) hN
    gcongr
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc _ ≤ P ^ 3 * (A * (P ^ 3) ^ 6 * Real.exp (-c * √(ε * P))) := by gcongr
      _ = _ := by ring

theorem unit_atTop : Tendsto unitScale atTop atTop :=
  tendsto_atTop_mono (fun _ => le_max_right _ _) (P70.B_tendsto.comp (tendsto_add_atTop_nat 1))

/-- The size is at most the square of the unit. -/
theorem size_le : ∀ᶠ n : ℕ in atTop, (n : ℝ) + 1 ≤ unitScale n ^ 2 := by
  have h : Tendsto (fun n : ℕ => Real.log ((n + 1 : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  filter_upwards [h.eventually_ge_atTop (Real.pi / 2)] with n hn
  have hpi := Real.pi_pos
  have h1 : √((n + 1 : ℕ) : ℝ) ≤ unitScale n := by
    refine le_trans ?_ (le_max_right _ _)
    unfold B
    calc √((n + 1 : ℕ) : ℝ) = 2 / Real.pi * √((n + 1 : ℕ) : ℝ) * (Real.pi / 2) := by field_simp
      _ ≤ _ := by gcongr
  calc (n : ℝ) + 1 = √((n + 1 : ℕ) : ℝ) ^ 2 := by rw [Real.sq_sqrt (Nat.cast_nonneg _)]; push_cast; ring
    _ ≤ _ := by gcongr

theorem unit_tendsto {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => exactPalmLaw n (unitScale n) {x | MapOff (ε * unitScale n) x.2.1.1.1}) atTop (𝓝 0) := by
  obtain ⟨A, c, hA, hc, h⟩ := pair_slice
  obtain ⟨C, hC, hsize⟩ := P1161.size_probability
  have hr : Tendsto (fun n : ℕ => C * ENNReal.ofReal (A * (unitScale n ^ 14 * Real.exp (-c * √(ε * unitScale n))))) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul ((rate (A := A) hc hε 14).comp unit_atTop) (.inr hC)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hr (.of_forall fun _ => zero_le) ?_
  filter_upwards [hsize, unit_atTop.eventually (h ε hε), size_le] with n h1 h2 h3
  have hP := unitScale_pos n
  set P := unitScale n
  have hprob : IsProbabilityMeasure (pairLaw P) := P659.pairLaw_probability P660.ring_law hP
  change 1 ≤ C * ((n + 1 : ℕ) : ℝ≥0∞) * pairLaw P (P594.sizeSet n) at h1
  have h0 : pairLaw P (P594.sizeSet n) ≠ 0 := fun h => by rw [h, mul_zero] at h1; exact absurd h1 (by simp)
  have ht := measure_ne_top (pairLaw P) (P594.sizeSet n)
  have hi : (pairLaw P (P594.sizeSet n))⁻¹ ≤ C * ((n + 1 : ℕ) : ℝ≥0∞) := by
    rw [← one_div]; exact ENNReal.div_le_of_le_mul h1
  rw [P594.exact_eq h0 ht, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply (mapOff_measurable _), inter_comm]
  refine (mul_le_mul' hi (h2 n)).trans ?_
  rw [mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)
  push_cast
  calc _ = A * (((n : ℝ) + 1) ^ 7 * Real.exp (-c * √(ε * P))) := by ring
    _ ≤ A * ((P ^ 2) ^ 7 * Real.exp (-c * √(ε * P))) := by gcongr
    _ = _ := by ring

/-- **No large loop is off the central window**, with probability tending to one. -/
theorem Gap2_of : CriticalFK.P1830.Gap2 := by
  intro κ Ω _ x hx ε hε
  have key : ∀ j, x.primary.law {ω | ∃ i : P1830.Loops (P704.bare x j ω),
      ε * x.primary.scale j ≤ S03.bluePerimeter (ST1.representative (P704.bare x j ω).2.1) i ∧
      ¬ S03.centralWindow (S03.bluePerimeter (ST1.representative (P704.bare x j ω).2.1) i)
        (S03.redPerimeter (ST1.representative (P704.bare x j ω).2.1) i)} =
      (x.primary.law.map (x.primary.finite j)) {z | MapOff (ε * x.primary.scale j) z.2.1.1.1} := fun j => by
    rw [Measure.map_apply (P704.finite_measurable hx j) (mapOff_measurable _)]; rfl
  simp_rw [key]
  cases κ with
  | free =>
    have h := hx.1.1.1
    simp_rw [fun j => (h.2.1 j).2.2]
    exact (free_tendsto hε).comp h.1
  | unit n =>
    have h := hx.1
    simp_rw [fun j => (h.2.2.1 j).2, h.2.1]
    exact (unit_tendsto hε).comp h.1

end CriticalFK.P1835

#print axioms CriticalFK.P1835.Gap2_of
