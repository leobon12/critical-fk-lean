import CriticalFK.P44TailSlabs

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P44
open S01

/-- Passing from the integer cutoff to the requested real cutoff costs at most two. -/
theorem floor_half_power {K : ℝ} (hK : 2 ≤ K) :
    (⌊K⌋₊ : ℝ) ^ (-1 / 2 : ℝ) ≤ 2 * K ^ (-1 / 2 : ℝ) := by
  have hN : 1 ≤ ⌊K⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hN0 : (0 : ℝ) < ⌊K⌋₊ := by exact_mod_cast (Nat.zero_lt_of_lt hN)
  have hN1 : (1 : ℝ) ≤ ⌊K⌋₊ := by exact_mod_cast hN
  have hKN : K ≤ 4 * (⌊K⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one K]
  have hs := Real.sqrt_le_sqrt hKN
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)] at hs
  norm_num at hs
  have he (x : ℝ) (hx : 0 ≤ x) : x ^ (-1 / 2 : ℝ) = (Real.sqrt x)⁻¹ := by
    rw [neg_div, Real.rpow_neg hx, ← Real.sqrt_eq_rpow]
  rw [he _ hN0.le, he _ (by linarith), ← one_div, ← one_div, mul_one_div,
    div_le_div_iff₀ (Real.sqrt_pos.2 hN0) (Real.sqrt_pos.2 (by linarith))]
  simpa using hs

/-- Summing the two unit-slab moment bounds. -/
theorem tail_from_slabs {s D : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hD : 0 < D)
    {M : ShapeSample → Measure ℂ} (hM : Measurable M)
    (H : ∀ k : ℕ, 1 ≤ k →
      Moment shapeLaw s (fun ω => M ω (cylinderSlab k (k + 1))) ≤
        ENNReal.ofReal (D * (1 + (k : ℝ)) ^ (-3 / 2 : ℝ)) ∧
      Moment shapeLaw s (fun ω => M ω (cylinderSlab (-(k : ℝ) - 1) (-(k : ℝ)))) ≤
        ENNReal.ofReal (D * (1 + (k : ℝ)) ^ (-3 / 2 : ℝ)))
    {K : ℝ} (hK : 2 ≤ K) :
    Moment shapeLaw s (fun ω => M ω (cylinderTail K)) ≤
      ENNReal.ofReal (8 * D * K ^ (-1 / 2 : ℝ)) := by
  let N := ⌊K⌋₊
  have hN : 1 ≤ N := Nat.le_floor (by norm_num; linarith)
  let A : ℕ → Set ℂ := fun j => cylinderSlab (j + N : ℕ) ((j + N : ℕ) + 1)
  let B : ℕ → Set ℂ := fun j => cylinderSlab (-((j + N : ℕ) : ℝ) - 1) (-((j + N : ℕ) : ℝ))
  have hma (j : ℕ) : Measurable (fun ω => (M ω (A j)) ^ s) :=
    ((Measure.measurable_coe (measurableSet_slab _ _)).comp hM).pow_const s
  have hmb (j : ℕ) : Measurable (fun ω => (M ω (B j)) ^ s) :=
    ((Measure.measurable_coe (measurableSet_slab _ _)).comp hM).pow_const s
  have hpoint (ω : ShapeSample) : (M ω (cylinderTail K)) ^ s ≤
      (∑' j, (M ω (A j)) ^ s) + ∑' j, (M ω (B j)) ^ s := by
    have hcov : M ω (cylinderTail K) ≤ (∑' j, M ω (A j)) + ∑' j, M ω (B j) :=
      (measure_mono (tail_cover K)).trans ((measure_union_le _ _).trans
        (add_le_add (measure_iUnion_le A) (measure_iUnion_le B)))
    exact (ENNReal.rpow_le_rpow hcov hs.1.le).trans
      ((ENNReal.rpow_add_le_add_rpow _ _ hs.1.le hs.2.le).trans
        (add_le_add (rpow_tsum_le _ hs.1 hs.2.le) (rpow_tsum_le _ hs.1 hs.2.le)))
  have hseries : (∑' j : ℕ, ENNReal.ofReal (D * (1 + ((j + N : ℕ) : ℝ)) ^ (-3 / 2 : ℝ))) ≤
      ENNReal.ofReal (2 * D * (N : ℝ) ^ (-1 / 2 : ℝ)) := by
    simp only [ENNReal.ofReal_mul hD.le, ENNReal.tsum_mul_left]
    refine (mul_le_mul' le_rfl (decay_series hN)).trans_eq ?_
    rw [← ENNReal.ofReal_mul hD.le]
    congr 1
    ring
  calc
    _ ≤ ∫⁻ ω, (∑' j, (M ω (A j)) ^ s) + ∑' j, (M ω (B j)) ^ s ∂shapeLaw :=
      lintegral_mono hpoint
    _ = (∑' j, Moment shapeLaw s (fun ω => M ω (A j))) +
        ∑' j, Moment shapeLaw s (fun ω => M ω (B j)) := by
      rw [lintegral_add_left (Measurable.tsum hma),
        lintegral_tsum (fun j => (hma j).aemeasurable), lintegral_tsum (fun j => (hmb j).aemeasurable)]
      rfl
    _ ≤ ENNReal.ofReal (2 * D * (N : ℝ) ^ (-1 / 2 : ℝ)) +
        ENNReal.ofReal (2 * D * (N : ℝ) ^ (-1 / 2 : ℝ)) := by
      apply add_le_add
      · exact (ENNReal.tsum_le_tsum fun j => (H (j + N) (by omega)).1).trans hseries
      · exact (ENNReal.tsum_le_tsum fun j => (H (j + N) (by omega)).2).trans hseries
    _ ≤ _ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have h := mul_le_mul_of_nonneg_left (floor_half_power hK) (by positivity : 0 ≤ 4 * D)
      dsimp [N]
      linarith

/-- Subcritical tails, uniformly in every drift in [0,1]. -/
theorem subcritical_tail {γ₀ s C : ℝ} (hγ₀ : 0 < γ₀) (hs : s ∈ Ioo (0 : ℝ) 1)
    (hC : 0 < C)
    (H : ∀ γ ∈ Ioo γ₀ 2, ∀ k : ℤ,
      Moment shapeLaw s (fun ω => cylinderChaos γ (lateralField ω)
        (cylinderSlab k (k + 1))) ≤ ENNReal.ofReal C) :
    ∃ D > 0, ∀ γ ∈ Ioo γ₀ 2, ∀ a ∈ Icc (0 : ℝ) 1, ∀ K : ℝ, 2 ≤ K →
      Moment shapeLaw s (fun ω => shapeMeasure γ a ω (cylinderTail K)) ≤
        ENNReal.ofReal (D * K ^ (-1 / 2 : ℝ)) := by
  obtain ⟨D, hD, hunit⟩ := unit_slab_moments hγ₀ hs.1 hC H
  exact ⟨8 * D, by positivity, fun γ hγ a ha K hK =>
    tail_from_slabs hs hD (measurable_shapeMeasure γ a) (hunit γ hγ a ha) hK⟩

end CriticalFK.P44
