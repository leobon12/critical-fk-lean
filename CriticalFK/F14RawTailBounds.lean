import CriticalFK.F14RawBlocks
import CriticalFK.F14LogIntegrability
import Mathlib.Analysis.SumIntegralComparisons

namespace CriticalFK.F14
open Filter MeasureTheory Set
open scoped Topology ENNReal

noncomputable def logTailPrimitive (x : ℝ) : ℝ := -(Real.log x + 1) / x

theorem logTailPrimitive_deriv {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt logTailPrimitive (Real.log x / x ^ 2) x := by
  have h := (((Real.hasDerivAt_log hx).add_const 1).neg).div (hasDerivAt_id x) hx
  convert! h using 1
  dsimp
  field_simp
  ring

theorem logTailPrimitive_atTop : Tendsto logTailPrimitive atTop (𝓝 0) := by
  have hlog : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)
  have hinv : Tendsto (fun x : ℝ => 1 / x) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero
  have h := (hlog.add hinv).neg
  simp only [add_zero, neg_zero] at h
  apply h.congr
  intro x
  unfold logTailPrimitive
  ring

theorem log_tail_integrable {a : ℝ} (ha : 1 ≤ a) :
    IntegrableOn (fun x : ℝ => Real.log x / x ^ 2) (Ioi a) := by
  apply integrableOn_Ioi_deriv_of_nonneg'
    (g := logTailPrimitive)
    (fun x hx => logTailPrimitive_deriv (by have := hx.out; linarith))
    (fun x hx => div_nonneg (Real.log_nonneg (by have := hx.out; linarith)) (sq_nonneg _))
  exact logTailPrimitive_atTop

theorem log_tail_integral {a : ℝ} (ha : 1 ≤ a) :
    (∫ x in Ioi a, Real.log x / x ^ 2) = (Real.log a + 1) / a := by
  have h := integral_Ioi_of_hasDerivAt_of_nonneg'
    (g := logTailPrimitive)
    (fun x hx => logTailPrimitive_deriv (by have := hx.out; linarith))
    (fun x hx => div_nonneg (Real.log_nonneg (by have := hx.out; linarith)) (sq_nonneg _))
    logTailPrimitive_atTop
  calc
    _ = 0 - logTailPrimitive a := h
    _ = _ := by unfold logTailPrimitive; ring

theorem log_div_square_antitone :
    AntitoneOn (fun x : ℝ => Real.log x / x ^ 2) (Ici 2) := by
  have hlog : (2 : ℝ)⁻¹ ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h ⊢
    exact h
  have he : Real.exp (2 : ℝ)⁻¹ ≤ 2 := by
    calc Real.exp (2 : ℝ)⁻¹ ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr hlog
      _ = 2 := Real.exp_log (by norm_num)
  have h := Real.log_div_self_rpow_antitoneOn (a := (2 : ℝ)) (by norm_num)
  simp only [Real.rpow_two] at h
  exact h.mono (Ici_subset_Ici.mpr he)

theorem log_square_tail_sum (N : ℕ) (hN : 1 ≤ N) :
    (∑' n : ℕ, Real.log ((n + N + 2 : ℕ) : ℝ) /
      (((n + N + 2 : ℕ) : ℝ) ^ 2)) ≤
      (Real.log ((N : ℝ) + 1) + 1) / ((N : ℝ) + 1) := by
  have hN' : (2 : ℝ) ≤ (N + 1 : ℕ) := by exact_mod_cast (by omega : 2 ≤ N + 1)
  have h := AntitoneOn.tsum_comp_add_le_integral (N + 1)
    (log_div_square_antitone.mono (Ici_subset_Ici.mpr hN'))
    (log_tail_integrable (by linarith : (1 : ℝ) ≤ (N + 1 : ℕ)))
    (fun x hx => div_nonneg (Real.log_nonneg (by have := hx.out; linarith)) (sq_nonneg _))
  rw [log_tail_integral (by linarith : (1 : ℝ) ≤ (N + 1 : ℕ))] at h
  simpa only [Nat.cast_add, Nat.cast_one, Nat.add_assoc, Nat.reduceAdd] using h

/-- The critical equivalent gives a global bound suited simultaneously to
the mixing tail and the centered truncated variance. -/
theorem criticalF_global_log_bound
    (ha : Tendsto (fun p : ℕ => criticalF p / logProfile p) atTop (𝓝 1)) :
    ∃ A : ℝ, 0 < A ∧ ∀ j : ℕ,
      criticalF j * ((j : ℝ) + 1) * ((j : ℝ) + 2) ≤ A * Real.log ((j : ℝ) + 2) := by
  have he : ∀ᶠ j : ℕ in atTop, criticalF j / logProfile j < 2 :=
    ha.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))
  obtain ⟨N, hN⟩ := eventually_atTop.1 he
  let C : ℝ := 96 / Real.pi ^ 2
  have hC : 0 < C := by dsimp [C]; positivity
  have ht (j : ℕ) (hj : max N 2 ≤ j) :
      criticalF j * ((j : ℝ) + 1) * ((j : ℝ) + 2) ≤ C * Real.log ((j : ℝ) + 2) := by
    have hj' : (2 : ℝ) ≤ j := by exact_mod_cast (by omega : 2 ≤ j)
    have hf : criticalF j ≤ 2 * logProfile j :=
      ((div_lt_iff₀ (logProfile_pos (by linarith))).mp (hN j (by omega))).le
    have hbase : criticalF j * (j : ℝ) ^ 2 ≤ (16 / Real.pi ^ 2) * Real.log j := by
      have heq : 2 * logProfile j = ((16 / Real.pi ^ 2) * Real.log j) / (j : ℝ) ^ 2 := by
        unfold logProfile
        ring
      rw [heq] at hf
      exact (le_div_iff₀ (sq_pos_of_pos (by linarith))).mp hf
    have hpoly : ((j : ℝ) + 1) * ((j : ℝ) + 2) ≤ 6 * (j : ℝ) ^ 2 := by
      nlinarith
    have hlog : Real.log (j : ℝ) ≤ Real.log ((j : ℝ) + 2) :=
      Real.log_le_log (by linarith) (by linarith)
    calc
      _ ≤ 6 * (criticalF j * (j : ℝ) ^ 2) := by
        nlinarith [mul_le_mul_of_nonneg_left hpoly (criticalF_pos partition_finite j).le]
      _ ≤ 6 * ((16 / Real.pi ^ 2) * Real.log j) :=
        mul_le_mul_of_nonneg_left hbase (by norm_num)
      _ = C * Real.log j := by dsimp [C]; ring
      _ ≤ C * Real.log ((j : ℝ) + 2) := mul_le_mul_of_nonneg_left hlog hC.le
  let g : ℕ → ℝ := fun j =>
    criticalF j * ((j : ℝ) + 1) * ((j : ℝ) + 2) / Real.log ((j : ℝ) + 2)
  have hg (j : ℕ) : 0 ≤ g j := by
    dsimp [g]
    have hf := (criticalF_pos partition_finite j).le
    exact div_nonneg (by positivity)
      (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) j]))
  let A := C + (∑ j ∈ Finset.range (max N 2), g j) + 1
  have hsum : 0 ≤ ∑ j ∈ Finset.range (max N 2), g j := Finset.sum_nonneg (fun j _ => hg j)
  have hCA : C ≤ A := by dsimp [A]; linarith
  refine ⟨A, by dsimp [A]; linarith, ?_⟩
  intro j
  have hlog : 0 < Real.log ((j : ℝ) + 2) :=
    Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) j])
  by_cases hj : max N 2 ≤ j
  · exact (ht j hj).trans (mul_le_mul_of_nonneg_right hCA hlog.le)
  · have hmem : j ∈ Finset.range (max N 2) := Finset.mem_range.mpr (by omega)
    have hgle : g j ≤ ∑ i ∈ Finset.range (max N 2), g i :=
      Finset.single_le_sum (fun i _ => hg i) hmem
    have hga : g j ≤ A := by dsimp [A]; linarith
    exact (div_le_iff₀ hlog).mp hga

theorem criticalF_log_majorant {A : ℝ}
    (hb : ∀ j : ℕ, criticalF j * ((j : ℝ) + 1) * ((j : ℝ) + 2) ≤
      A * Real.log ((j : ℝ) + 2)) (j : ℕ) :
    criticalF j ≤ 2 * A * (Real.log ((j : ℝ) + 2) / ((j : ℝ) + 2) ^ 2) := by
  have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
  have hpoly : ((j : ℝ) + 2) ^ 2 ≤ 2 * ((j : ℝ) + 1) * ((j : ℝ) + 2) := by
    nlinarith
  rw [← mul_div_assoc]
  apply (le_div_iff₀ (sq_pos_of_pos (by linarith))).mpr
  nlinarith [hb j, mul_le_mul_of_nonneg_left hpoly (criticalF_pos partition_finite j).le]

theorem log_div_square_summable :
    Summable (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ) ^ 2) := by
  apply AntitoneOn.summable_of_integrableOn_Ioi (N := 2)
    (f := fun x : ℝ => Real.log x / x ^ 2)
  · simpa only [Nat.cast_ofNat] using log_div_square_antitone
  · exact log_tail_integrable (by norm_num)
  · intro x hx
    apply div_nonneg _ (sq_nonneg _)
    apply Real.log_nonneg
    have hx' : (2 : ℝ) < x := hx
    linarith

/-- Explicit tail bound for the perimeter used to mix the two increment signs. -/
theorem criticalF_mixing_tail_bound {A : ℝ} (hA : 0 ≤ A)
    (hb : ∀ j : ℕ, criticalF j * ((j : ℝ) + 1) * ((j : ℝ) + 2) ≤
      A * Real.log ((j : ℝ) + 2)) (N : ℕ) (hN : 1 ≤ N) :
    (∑' n : ℕ, criticalF (n + N)) ≤
      2 * A * ((Real.log ((N : ℝ) + 1) + 1) / ((N : ℝ) + 1)) := by
  have hs' : Summable (fun n : ℕ => Real.log ((n + N + 2 : ℕ) : ℝ) /
      ((n + N + 2 : ℕ) : ℝ) ^ 2) := log_div_square_summable.comp_injective (fun (a b : ℕ) (h : a + N + 2 = b + N + 2) => by omega)
  have hf : Summable (fun n : ℕ => criticalF (n + N)) :=
    criticalF_hasSum.summable.comp_injective
    (fun (a b : ℕ) (h : a + N = b + N) => by omega)
  calc
    _ ≤ ∑' n : ℕ, 2 * A * (Real.log ((n + N + 2 : ℕ) : ℝ) /
        (((n + N + 2 : ℕ) : ℝ) ^ 2)) := by
      apply Summable.tsum_le_tsum _ hf (hs'.mul_left (2 * A))
      intro n
      simpa only [Nat.cast_add, Nat.cast_ofNat] using criticalF_log_majorant hb (n + N)
    _ = 2 * A * ∑' n : ℕ, Real.log ((n + N + 2 : ℕ) : ℝ) /
        (((n + N + 2 : ℕ) : ℝ) ^ 2) := tsum_mul_left
    _ ≤ _ := mul_le_mul_of_nonneg_left (log_square_tail_sum N hN) (by positivity)

theorem rawPairTest_truncated_variance_bound {A : ℝ} (hA : 0 ≤ A)
    (hb : ∀ j : ℕ, criticalF j * ((j : ℝ) + 1) * ((j : ℝ) + 2) ≤
      A * Real.log ((j : ℝ) + 2)) (N : ℕ) :
    (∑ j ∈ Finset.range N, rawPairTest j (fun x => (x + 1) ^ 2)) ≤
      A * N * Real.log ((N : ℝ) + 2) / 2 := by
  rw [rawPairTest_truncated_centered_second]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  calc
    _ ≤ ∑ j ∈ Finset.range N, A * Real.log ((N : ℝ) + 2) := by
      apply Finset.sum_le_sum
      intro j hj
      apply (hb j).trans
      apply mul_le_mul_of_nonneg_left _ hA
      apply Real.log_le_log (by positivity)
      have hj' : (j : ℝ) ≤ N := by exact_mod_cast (Finset.mem_range.mp hj).le
      linarith
    _ = _ := by simp; ring

end CriticalFK.F14
