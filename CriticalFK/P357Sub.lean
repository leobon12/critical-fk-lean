import CriticalFK.P357Rec

/-! One deterministic sequence of radii along which almost every field is read on every window. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P357
open P356

/-- The mean square error of the `j`-th test. -/
def mse (j : ℕ) (η : ℝ) : ℝ :=
  ∫ h, |S16.testedLogBallReader (S01.criticalChaos h) m0 η (fam j) - h (fam j)| ^ 2 ∂Q

theorem exists_rad : ∃ η : ℕ → ℝ, (∀ k, 0 < η k) ∧ Tendsto η atTop (𝓝 0) ∧
    ∀ j k, j ≤ k → mse j (η k) ≤ (1 / 2) ^ k := by
  have H : ∀ k : ℕ, ∃ η : ℝ, 0 < η ∧ η ≤ 1 / ((k : ℝ) + 1) ∧ ∀ j ≤ k, mse j η ≤ (1 / 2) ^ k := by
    intro k
    have h1 : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ j ∈ Finset.range (k + 1), mse j η ≤ (1 / 2) ^ k :=
      (Finset.eventually_all _).2 fun j _ =>
        (plane_tendsto (fam j)).eventually (ge_mem_nhds (by positivity))
    have h2 : ∀ᶠ η in 𝓝[>] (0 : ℝ), η ∈ Ioc (0 : ℝ) (1 / ((k : ℝ) + 1)) :=
      Ioc_mem_nhdsGT (by positivity)
    obtain ⟨η, a, b⟩ := (h1.and h2).exists
    exact ⟨η, b.1, b.2, fun j hj => a j (Finset.mem_range.2 (Nat.lt_succ_of_le hj))⟩
  choose η h1 h2 h3 using H
  exact ⟨η, h1, squeeze_zero (fun k => (h1 k).le) h2 tendsto_one_div_add_atTop_nhds_zero_nat,
    fun j k hjk => h3 k j hjk⟩

def rad : ℕ → ℝ := exists_rad.choose
theorem rad_pos (k : ℕ) : 0 < rad k := exists_rad.choose_spec.1 k
theorem rad_lim : Tendsto rad atTop (𝓝 0) := exists_rad.choose_spec.2.1
theorem rad_mse {j k : ℕ} (h : j ≤ k) : mse j (rad k) ≤ (1 / 2) ^ k := exists_rad.choose_spec.2.2 j k h

/-- Summable means give almost sure convergence to `0`. -/
theorem ae_zero {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {f : ℕ → Ω → ℝ} (h0 : ∀ k ω, 0 ≤ f k ω)
    (hi : ∀ k, Integrable (f k) P) {j : ℕ} (hs : ∀ k, j ≤ k → ∫ ω, f k ω ∂P ≤ (1 / 2) ^ k) :
    ∀ᵐ ω ∂P, Tendsto (fun k => f k ω) atTop (𝓝 0) := by
  have hm : ∀ k, AEMeasurable (fun ω => ENNReal.ofReal (f (k + j) ω)) P := fun k =>
    (hi (k + j)).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have h1 : ∫⁻ ω, ∑' k, ENNReal.ofReal (f (k + j) ω) ∂P ≠ ⊤ := by
    rw [lintegral_tsum hm]
    have hg : Summable fun k : ℕ => (1 / 2 : ℝ) ^ (k + j) :=
      (summable_nat_add_iff j).2 (summable_geometric_of_lt_one (by norm_num) (by norm_num))
    refine ne_top_of_le_ne_top hg.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum fun k => ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal (hi _) (ae_of_all _ (h0 _))]
    exact ENNReal.ofReal_le_ofReal (hs _ (Nat.le_add_left _ _))
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hm) h1] with ω hω
  have h2 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne
  have h3 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h2
  have h4 : Tendsto (fun k => f (k + j) ω) atTop (𝓝 0) := by
    refine h3.congr fun k => ?_
    exact ENNReal.toReal_ofReal (h0 _ _)
  exact (tendsto_add_atTop_iff_nat j).1 h4

/-- **Almost every whole-plane field is read from its critical chaos.** -/
theorem plane_rec : ∀ᵐ h : PlaneField ∂Q, Rec rad ⊤ (S01.criticalChaos h) h := by
  refine ae_all_iff.2 fun j => ?_
  have hc : Continuous fun y => fam j y := (fam j).contDiff.continuous
  have h1 : ∀ᵐ h : PlaneField ∂Q, ∀ k, Integrable (rd (S01.criticalChaos h) (rad k) j) := by
    refine ae_all_iff.2 fun k => ?_
    filter_upwards [(err_int (rad_pos k) hc (fam j).hasCompactSupport).prod_right_ae] with h hh
    have i2 : Integrable fun y => fam j y * h (bmp (rad k) y) :=
      (hc.mul (bmp_cont (rad_pos k) h)).integrable_of_hasCompactSupport
        (fam j).hasCompactSupport.mul_right
    refine (i2.add hh).congr (ae_of_all _ fun y => ?_)
    show fam j y * h (bmp (rad k) y) +
      fam j y * (S16.logBallReader (S01.criticalChaos h) m0 (rad k) y - h (bmp (rad k) y)) =
      fam j y * S16.logBallReader (S01.criticalChaos h) m0 (rad k) y
    ring
  have h2 := ae_zero (P := Q) (j := j) (f := fun k h =>
    |S16.testedLogBallReader (S01.criticalChaos h) m0 (rad k) (fam j) - h (fam j)| ^ 2)
    (fun k h => by positivity) (fun k => plane_int (fam j) (rad_pos k)) fun k hk => rad_mse hk
  filter_upwards [h1, h2] with h a b _
  refine ⟨Eventually.of_forall a, ?_⟩
  rw [Lib.N2_3.asTest_self]
  have h3 := b.sqrt
  simp only [Real.sqrt_sq (abs_nonneg _), Real.sqrt_zero] at h3
  exact tendsto_sub_nhds_zero_iff.1 (tendsto_zero_iff_abs_tendsto_zero _ |>.2 h3)

end CriticalFK.P357
