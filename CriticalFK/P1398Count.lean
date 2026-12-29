import CriticalFK.P398Scales

/-! The number of levels is at least a multiple of `N`; residue classes are spaced. -/
noncomputable section
open Filter Set
open scoped ENNReal Topology
namespace CriticalFK.P1398

lemma level_count {c : S20.ScaleParameters} {s : ℕ → S20.LargeParameters}
    (hs : S20.AdmissibleSequence c s) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ n in atTop, 1 ≤ (s n).N ∧
      κ * (s n).N ≤ ((S20.logLevels c (s n)).card : ℝ) := by
  have hR : (0:ℝ) < Real.log c.shellRatio :=
    Real.log_pos (by exact_mod_cast (show 1 < c.shellRatio from hs.1.2.2.2.2.2.2.2))
  have hab : 0 < c.bMinus - c.aPlus := sub_pos.2 hs.1.2.2.1
  refine ⟨(c.bMinus - c.aPlus) / (2 * Real.log c.shellRatio), by positivity, ?_⟩
  obtain ⟨K,hK⟩ := exists_nat_ge (2 * Real.log c.shellRatio / (c.bMinus - c.aPlus))
  filter_upwards [hs.2.2.2.1.eventually_ge_atTop (max 1 K)] with n hn
  have hn1 : 1 ≤ (s n).N := (le_max_left _ _).trans hn
  have hn2 : (K:ℝ) ≤ (s n).N := by exact_mod_cast (le_max_right _ _).trans hn
  refine ⟨hn1, ?_⟩
  have h1 := hK.trans hn2
  rw [div_le_iff₀ hab] at h1
  set x := c.aPlus * (s n).N / Real.log c.shellRatio
  set y := c.bMinus * (s n).N / Real.log c.shellRatio
  have hc : ((S20.logLevels c (s n)).card : ℝ) ≥ y - x - 1 := by
    unfold S20.logLevels
    rw [Int.card_Icc]
    have h2 : (⌊y⌋ + 1 - ⌈x⌉ : ℤ) ≤ ((⌊y⌋ + 1 - ⌈x⌉).toNat : ℤ) := Int.self_le_toNat _
    have h3 : ((⌊y⌋ + 1 - ⌈x⌉ : ℤ) : ℝ) ≤ ((⌊y⌋ + 1 - ⌈x⌉).toNat : ℝ) := by exact_mod_cast h2
    push_cast at h3
    linarith [Int.lt_floor_add_one y, Int.ceil_lt_add_one x]
  have hxy : y - x = 2 * ((c.bMinus - c.aPlus) / (2 * Real.log c.shellRatio) * (s n).N) := by
    simp only [x, y]; field_simp
  have h4 : 1 ≤ (c.bMinus - c.aPlus) / (2 * Real.log c.shellRatio) * (s n).N := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
  linarith

lemma class_spaced {m : ℕ} (hm : 0 < m) {i j : ℤ} (hij : i < j)
    (h : (i % (m:ℤ)).toNat = (j % (m:ℤ)).toNat) : i + m ≤ j := by
  have hm' : (m:ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  have h1 := Int.emod_nonneg i hm'
  have h2 := Int.emod_nonneg j hm'
  have h3 : i % (m:ℤ) = j % (m:ℤ) := by omega
  have h4 : (m:ℤ) ∣ j - i := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.1 h3.symm)
  linarith [Int.le_of_dvd (by omega) h4]

/-- A bound for every spaced list gives a bound for the average over all levels. -/
lemma average_classes (L : Finset ℤ) {m : ℕ} (hm : 0 < m) (F : ℤ → ℝ≥0∞) {U V N κ : ℝ}
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hκ : 0 < κ) (hN : 1 ≤ N) (hL : κ * N ≤ L.card)
    (h : ∀ S ⊆ L, (∀ i ∈ S, ∀ j ∈ S, i < j → i + m ≤ j) →
      ∑ i ∈ S, F i ≤ ENNReal.ofReal (U * N + V * S.card)) :
    (∑ i ∈ L, F i) / (L.card : ℝ≥0∞) ≤ ENNReal.ofReal (m * U / κ + V) := by
  let φ : ℤ → ℕ := fun i => (i % (m:ℤ)).toNat
  have hφ : ∀ i ∈ L, φ i ∈ Finset.range m := fun i _ => by
    have := Int.emod_lt_of_pos i (show (0:ℤ) < m by exact_mod_cast hm)
    have := Int.emod_nonneg i (show (m:ℤ) ≠ 0 by exact_mod_cast hm.ne')
    simp only [φ, Finset.mem_range]; omega
  have hN0 : 0 ≤ N := by linarith
  have hLp : (0:ℝ) < L.card := lt_of_lt_of_le (by positivity) hL
  have h1 : ∑ i ∈ L, F i ≤ ENNReal.ofReal (m * (U * N) + V * L.card) := by
    rw [← Finset.sum_fiberwise_of_maps_to hφ]
    refine (Finset.sum_le_sum fun k _ => h (L.filter fun i => φ i = k) (Finset.filter_subset _ _)
      fun i hi j hj hij => class_spaced hm hij
        ((Finset.mem_filter.1 hi).2.trans (Finset.mem_filter.1 hj).2.symm)).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum, Finset.card_eq_sum_card_fiberwise hφ]
    push_cast; rfl
  refine (ENNReal.div_le_div_right h1 _).trans ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos hLp]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_le_iff₀ hLp, add_mul]
  have h2 : (m:ℝ) * (U * N) = m * U / κ * (κ * N) := by field_simp
  rw [h2]
  gcongr

end CriticalFK.P1398
