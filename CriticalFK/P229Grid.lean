import CriticalFK.P151Jumps
import CriticalFK.P31SmallJumpMaximal
import Mathlib.Order.Filter.AtTopBot.Floor

/-! P229: the symmetric jump sums converge along EVERY cutoff δ → 0, not only along the powers
of 1/2. The maximal inequality gives the cutoffs 1/(k+1)²; between two of them the strong law
for the number of jumps is enough. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
namespace CriticalFK.P229
open P31 P151

/-- The path is the uniform limit of its symmetric jump sums, for every cutoff. -/
def FullRecovery (f : ℝ≥0 → ℝ) (T : ℝ≥0) : Prop :=
  ∀ η > 0, ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ t ≤ T, |f t - f 0 - largeSum f δ t| < η

def grid (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1) ^ 2

theorem grid_pos (k : ℕ) : 0 < grid k := by unfold grid; positivity

/-- The number of jumps of both signs. -/
def CountLaw (f : ℝ≥0 → ℝ) (T : ℝ≥0) : Prop :=
  Tendsto (fun δ : ℝ => δ * ((largeJumps f δ T).ncard : ℝ)) (𝓝[>] 0) (𝓝 (T : ℝ))

theorem sum_diff {f : ℝ≥0 → ℝ} (hf : IsCadlag f) {δ g : ℝ} (hδ : 0 < δ) (hg : δ ≤ g)
    {t T : ℝ≥0} (ht : t ≤ T) : |largeSum f δ t - largeSum f g t| ≤
      g * (((largeJumps f δ T).ncard : ℝ) - ((largeJumps f g T).ncard : ℝ)) := by
  have fT := finite_largeJumps hf hδ T
  have ft := finite_largeJumps hf hδ t
  have hs : ∀ r, largeJumps f g r ⊆ largeJumps f δ r := fun r u hu => ⟨hu.1, hg.trans_lt hu.2⟩
  have e : largeSum f δ t - largeSum f g t =
      ∑ᶠ u ∈ largeJumps f δ t \ largeJumps f g t, MoT.Lev.jump f u := by
    unfold largeSum
    rw [← finsum_mem_inter_add_sdiff (s := largeJumps f δ t) (largeJumps f g t) ft,
      inter_eq_right.2 (hs t)]
    ring
  have hfin := ft.subset (sdiff_subset (t := largeJumps f g t))
  rw [e, finsum_mem_eq_finite_toFinset_sum _ hfin]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h1 : ∀ u ∈ hfin.toFinset, |MoT.Lev.jump f u| ≤ g := by
    intro u hu
    obtain ⟨a, b⟩ := hfin.mem_toFinset.1 hu
    exact not_lt.1 fun h => b ⟨a.1, h⟩
  refine (Finset.sum_le_card_nsmul _ _ _ h1).trans ?_
  rw [nsmul_eq_mul, mul_comm, ← ncard_eq_toFinset_card _ hfin]
  refine mul_le_mul_of_nonneg_left ?_ (hδ.le.trans hg)
  have h2 : (largeJumps f δ t \ largeJumps f g t).ncard ≤
      (largeJumps f δ T \ largeJumps f g T).ncard := by
    refine ncard_le_ncard ?_ (fT.subset sdiff_subset)
    rintro u ⟨a, b⟩
    exact ⟨⟨⟨a.1.1, a.1.2.trans ht⟩, a.2⟩, fun h => b ⟨a.1, h.2⟩⟩
  have h3 := ncard_sdiff_add_ncard_of_subset (hs T) fT
  have h4 : ((largeJumps f δ T \ largeJumps f g T).ncard : ℝ) + ((largeJumps f g T).ncard : ℝ) =
      ((largeJumps f δ T).ncard : ℝ) := by exact_mod_cast h3
  have h5 : ((largeJumps f δ t \ largeJumps f g t).ncard : ℝ) ≤
      ((largeJumps f δ T \ largeJumps f g T).ncard : ℝ) := by exact_mod_cast h2
  linarith

/-- The grid index just above `δ`. -/
def idx (δ : ℝ) : ℕ := ⌊(Real.sqrt δ)⁻¹⌋₊ - 1

theorem idx_facts : ∀ᶠ δ : ℝ in 𝓝[>] 0, ((idx δ : ℝ) + 1) = ⌊(Real.sqrt δ)⁻¹⌋₊ := by
  have h : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < 1 := by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with _ h using h.2
  filter_upwards [h, self_mem_nhdsWithin] with δ h1 h0
  have h0 : (0 : ℝ) < δ := h0
  have h2 : 1 ≤ ⌊(Real.sqrt δ)⁻¹⌋₊ := by
    rw [Nat.one_le_floor_iff, one_le_inv₀ (Real.sqrt_pos.2 h0)]
    exact Real.sqrt_le_one.2 h1.le
  unfold idx
  rw [Nat.cast_sub h2]; simp

theorem sqrt_inv_tendsto : Tendsto (fun δ : ℝ => (Real.sqrt δ)⁻¹) (𝓝[>] 0) atTop := by
  refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
  · have := Real.continuous_sqrt.tendsto 0
    rw [Real.sqrt_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with δ hδ using Real.sqrt_pos.2 hδ

theorem idx_tendsto : Tendsto idx (𝓝[>] 0) atTop :=
  (tendsto_sub_atTop_nat 1).comp (tendsto_nat_floor_atTop.comp sqrt_inv_tendsto)

theorem ratio_tendsto : Tendsto (fun δ => grid (idx δ) / δ) (𝓝[>] 0) (𝓝 1) := by
  have h := ((tendsto_nat_floor_div_atTop (R := ℝ)).comp sqrt_inv_tendsto).inv₀ one_ne_zero
  have h2 := h.pow 2
  rw [inv_one, one_pow] at h2
  refine h2.congr' ?_
  filter_upwards [idx_facts, self_mem_nhdsWithin] with δ h1 h0
  have h0 : (0 : ℝ) < δ := h0
  have hs := Real.sq_sqrt h0.le
  have hs0 := Real.sqrt_pos.2 h0
  unfold grid
  rw [h1]
  simp only [Function.comp, inv_div]
  rw [div_pow, inv_pow, hs]
  field_simp

theorem grid_ge : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ≤ grid (idx δ) := by
  filter_upwards [idx_facts, self_mem_nhdsWithin] with δ h1 h0
  have h0 : (0 : ℝ) < δ := h0
  have hs0 := Real.sqrt_pos.2 h0
  have h2 : (0 : ℝ) < (idx δ : ℝ) + 1 := by positivity
  unfold grid
  rw [le_div_iff₀ (by positivity)]
  have h3 : ((idx δ : ℝ) + 1) * Real.sqrt δ ≤ 1 := by
    rw [h1]
    calc (⌊(Real.sqrt δ)⁻¹⌋₊ : ℝ) * Real.sqrt δ ≤ (Real.sqrt δ)⁻¹ * Real.sqrt δ :=
          mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) hs0.le
      _ = 1 := inv_mul_cancel₀ hs0.ne'
  calc δ * ((idx δ : ℝ) + 1) ^ 2 = (((idx δ : ℝ) + 1) * Real.sqrt δ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt h0.le]; ring
    _ ≤ 1 := pow_le_one₀ (by positivity) h3

/-- **From the grid to every cutoff.** -/
theorem full_of_grid {f : ℝ≥0 → ℝ} (hf : IsCadlag f) {T : ℝ≥0} (hN : CountLaw f T)
    (h : ∀ η > 0, ∀ᶠ k : ℕ in atTop, ∀ t ≤ T, |f t - f 0 - largeSum f (grid k) t| < η) :
    FullRecovery f T := by
  intro η hη
  have hg0 : Tendsto (fun δ => grid (idx δ)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun δ => grid_pos _⟩
    have h1 := ratio_tendsto.mul (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0)))
    rw [one_mul] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ h0
    exact div_mul_cancel₀ _ (ne_of_gt h0)
  have h2 : Tendsto (fun δ => grid (idx δ) * (((largeJumps f δ T).ncard : ℝ) -
      ((largeJumps f (grid (idx δ)) T).ncard : ℝ))) (𝓝[>] 0) (𝓝 0) := by
    have h3 := (ratio_tendsto.mul hN).sub (hN.comp hg0)
    rw [one_mul, sub_self] at h3
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ h0
    have h0 : δ ≠ 0 := ne_of_gt h0
    simp only [Function.comp]
    field_simp
  filter_upwards [idx_tendsto.eventually (h (η / 2) (half_pos hη)),
    h2.eventually_lt_const (half_pos hη), grid_ge, self_mem_nhdsWithin] with δ a b c h0 t ht
  have h5 := sum_diff hf h0 c ht
  have h6 := a t ht
  have e : f t - f 0 - largeSum f δ t = (f t - f 0 - largeSum f (grid (idx δ)) t) -
      (largeSum f δ t - largeSum f (grid (idx δ)) t) := by ring
  rw [e]
  refine (abs_sub _ _).trans_lt ?_
  linarith

end CriticalFK.P229
