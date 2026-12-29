import CriticalFK.F14Likelihood
import CriticalFK.I01StatementsMainExperiment

/-! P509: counting the tested times of one interval; the steps of the path (pp. 181-182). -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Classical
namespace CriticalFK.P509
open I01 F14 S08 S19

theorem T_pos (s : S20.LargeParameters) : 0 < s.T := by
  unfold S20.LargeParameters.T; exact_mod_cast segmentBudget_pos s.p

theorem spacing_half (T b : ℝ) (N : ℕ) : timeWidth T (b * N) / 2 ≤ gridSpacing T b N := by
  have h1 := Nat.lt_floor_add_one (timeWidth T (b * N))
  have h2 : ((⌊timeWidth T (b * N)⌋₊ : ℕ) : ℝ) ≤ gridSpacing T b N := by
    exact_mod_cast le_max_right _ _
  have h3 : (1 : ℝ) ≤ gridSpacing T b N := by exact_mod_cast le_max_left _ _
  linarith

/-- Number of multiples of `g` in a half-open interval of width `W`. -/
theorem grid_count (S : Finset ℕ) (g : ℕ) (hg : 0 < g) (l W : ℝ) (hl : 0 ≤ l) (hW : 0 ≤ W)
    (h : ∀ t ∈ S, t % g = 0 ∧ l ≤ (t : ℝ) ∧ (t : ℝ) < l + W) : (S.card : ℝ) ≤ W / g + 1 := by
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  have hc : S.card ≤ (Finset.Ico ⌈l / g⌉₊ ⌈(l + W) / g⌉₊).card := by
    refine Finset.card_le_card_of_injOn (fun t => t / g) (fun t ht => ?_) fun t ht u hu htu => ?_
    · obtain ⟨h0, h1, h2⟩ := h t ht
      have he : ((t / g : ℕ) : ℝ) = t / g := Nat.cast_div (Nat.dvd_of_mod_eq_zero h0) hg'.ne'
      refine Finset.mem_coe.2 (Finset.mem_Ico.2 ⟨Nat.ceil_le.2 ?_, Nat.lt_ceil.2 ?_⟩)
      · rw [he]; gcongr
      · rw [he]; gcongr
    · have a := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero (h t ht).1)
      have b := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero (h u hu).1)
      have c : t / g = u / g := htu
      rw [← a, ← b, c]
  rw [Nat.card_Ico] at hc
  have hu : (⌈(l + W) / g⌉₊ : ℝ) < (l + W) / g + 1 := Nat.ceil_lt_add_one (by positivity)
  have hd : l / g ≤ (⌈l / g⌉₊ : ℝ) := Nat.le_ceil _
  have hm : ⌈l / (g : ℝ)⌉₊ ≤ ⌈(l + W) / g⌉₊ := Nat.ceil_mono (by gcongr; linarith)
  have hc' : (S.card : ℝ) ≤ (⌈(l + W) / g⌉₊ : ℝ) - ⌈l / (g : ℝ)⌉₊ := by
    rw [← Nat.cast_sub hm]; exact_mod_cast hc
  have he : (l + W) / g = l / g + W / g := add_div _ _ _
  linarith

theorem candidate_iff (c : S20.ScaleParameters) (s : S20.LargeParameters) (j : ℕ) (t : ℤ)
    (h : t ∈ mainCandidates c s j) : ∃ m : ℕ, (m : ℤ) = t ∧
    m % gridSpacing s.T c.exponents.b s.N = 0 ∧
    s.T * Real.exp (-c.exponents.a * s.N) < (m : ℝ) ∧
    (m : ℝ) < s.T * (1 - Real.exp (-c.exponents.a * s.N)) ∧
    (j : ℝ) * timeWidth s.T s.N ≤ (m : ℝ) ∧
    (m : ℝ) < ((j : ℝ) + 1) * timeWidth s.T s.N := by
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 h
  exact ⟨m, rfl, (Finset.mem_filter.1 hm).2⟩

theorem candidate_card (c : S20.ScaleParameters) (s : S20.LargeParameters) (j : ℕ)
    (hb : 1 ≤ c.exponents.b) : ((mainCandidates c s j).card : ℝ) ≤
      3 * Real.exp ((c.exponents.b - 1) * s.N) := by
  have hT := T_pos s
  have hg : 0 < gridSpacing s.T c.exponents.b s.N := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hg' : (0 : ℝ) < gridSpacing s.T c.exponents.b s.N := by exact_mod_cast hg
  have hW : 0 < timeWidth s.T s.N := mul_pos hT (Real.exp_pos _)
  have h1 : ((mainCandidates c s j).card : ℝ) ≤
      timeWidth s.T s.N / gridSpacing s.T c.exponents.b s.N + 1 := by
    refine le_trans (Nat.cast_le.2 Finset.card_image_le)
      (grid_count _ _ hg (j * timeWidth s.T s.N) _ (by positivity) hW.le fun t ht => ?_)
    obtain ⟨a, -, -, b, d⟩ := (Finset.mem_filter.1 ht).2
    exact ⟨a, b, by linarith⟩
  have h2 : timeWidth s.T s.N / gridSpacing s.T c.exponents.b s.N ≤
      2 * Real.exp ((c.exponents.b - 1) * s.N) := by
    rw [div_le_iff₀ hg']
    have he : timeWidth s.T s.N = 2 * Real.exp ((c.exponents.b - 1) * s.N) *
        (timeWidth s.T (c.exponents.b * s.N) / 2) := by
      have : Real.exp (-(s.N : ℝ)) = Real.exp ((c.exponents.b - 1) * s.N) *
          Real.exp (-(c.exponents.b * s.N)) := by rw [← Real.exp_add]; congr 1; ring
      unfold timeWidth; rw [this]; ring
    rw [he]
    exact mul_le_mul_of_nonneg_left (spacing_half _ _ _) (by positivity)
  have h3 : 1 ≤ Real.exp ((c.exponents.b - 1) * s.N) :=
    Real.one_le_exp (mul_nonneg (by linarith) (Nat.cast_nonneg _))
  linarith

theorem path_step (z : FiniteBalancedSample) (i : ℕ) (a : Fin 2) :
    z.path (i + 1) a - z.path i a =
      if (if a = (0 : Fin 2) then (z.increment i).1 = .left else (z.increment i).1 = .right)
        then (z.increment i).2 else 0 := by
  have h1 : ((i : ℤ) + 1).toNat = i + 1 := by omega
  have h2 : ((i : ℤ)).toNat = i := by omega
  simp only [FiniteBalancedSample.path, h1, h2, Finset.sum_range_succ, add_sub_cancel_left]
  by_cases h : a = 0 <;> simp [h]

end CriticalFK.P509
