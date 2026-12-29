import CriticalFK.S10StatementsReconstruction

/-! Smooth cutoffs on a square grid, with derivative bounds independent of the scale. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal

namespace CriticalFK.P200
open CriticalFK.S10

/-- One-dimensional grid bump: supported in `[-1,1]`, its integer translates add up to one. -/
def hat (x : ℝ) : ℝ := Real.smoothTransition (x + 1) - Real.smoothTransition x

theorem contDiff_hat : ContDiff ℝ (⊤ : ℕ∞) hat := by
  unfold hat
  exact (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).sub
    Real.smoothTransition.contDiff

theorem hat_eq_zero {x : ℝ} (hx : 1 ≤ |x|) : hat x = 0 := by
  unfold hat
  rcases le_abs.1 hx with h | h
  · rw [Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.one_of_one_le h, sub_self]
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith), sub_self]

theorem sum_hat {N : ℕ} {x : ℝ} (hx : |x| ≤ N) :
    ∑ i ∈ Finset.range (2 * N + 1), hat (x - ((i : ℝ) - N)) = 1 := by
  have h := Finset.sum_range_sub' (fun i : ℕ => Real.smoothTransition (x + N + 1 - i)) (2 * N + 1)
  have e : ∑ i ∈ Finset.range (2 * N + 1), hat (x - ((i : ℝ) - N)) =
      ∑ i ∈ Finset.range (2 * N + 1), (Real.smoothTransition (x + N + 1 - (i : ℝ)) -
        Real.smoothTransition (x + N + 1 - ((i + 1 : ℕ) : ℝ))) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold hat
    congr 2 <;> push_cast <;> ring
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  rw [e, h, Real.smoothTransition.one_of_one_le (by push_cast; linarith),
    Real.smoothTransition.zero_of_nonpos (by push_cast; linarith), sub_zero]

/-- The fixed planar bump. -/
def tile (u : ℂ) : ℝ := hat (4 * u.re) * hat (4 * u.im)

theorem contDiff_tile : ContDiff ℝ (⊤ : ℕ∞) tile :=
  (contDiff_hat.comp (contDiff_const.mul Complex.reCLM.contDiff)).mul
    (contDiff_hat.comp (contDiff_const.mul Complex.imCLM.contDiff))

theorem tile_support {u : ℂ} (hu : tile u ≠ 0) : ‖u‖ ≤ 1 / 2 := by
  have h1 : |4 * u.re| < 1 := by
    by_contra h
    exact hu (by unfold tile; rw [hat_eq_zero (not_lt.1 h), zero_mul])
  have h2 : |4 * u.im| < 1 := by
    by_contra h
    exact hu (by unfold tile; rw [hat_eq_zero (not_lt.1 h), mul_zero])
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h1 h2
  linarith [Complex.norm_le_abs_re_add_abs_im u]

theorem tile_tsupport : tsupport tile ⊆ Metric.closedBall 0 (1 / 2) :=
  closure_minimal (fun u hu => by simpa using tile_support hu) Metric.isClosed_closedBall

theorem tile_compact : HasCompactSupport tile :=
  (isCompact_closedBall (0 : ℂ) (1 / 2)).of_isClosed_subset isClosed_closure tile_tsupport

/-- Bounded derivatives up to order three. -/
theorem exists_deriv_bound {f : ℂ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k ≤ 3, ∀ z, ‖iteratedFDeriv ℝ k f z‖ ≤ C := by
  have h (k : ℕ) : ∃ C : ℝ, ∀ z, ‖iteratedFDeriv ℝ k f z‖ ≤ C :=
    (hf.continuous_iteratedFDeriv (by exact_mod_cast le_top)).bounded_above_of_compact_support
      (hc.iteratedFDeriv k)
  choose C hC using h
  have hp (k : ℕ) : 0 ≤ C k := (norm_nonneg _).trans (hC k 0)
  refine ⟨∑ k ∈ Finset.range 4, C k, Finset.sum_nonneg fun k _ => hp k, fun k hk z => ?_⟩
  exact (hC k z).trans (Finset.single_le_sum (f := C) (fun k _ => hp k)
    (Finset.mem_range.2 (by omega)))

/-- A smooth function read near `c` at the scale `δ`, cut off by the fixed bump. -/
def zoomed (f : ℂ → ℝ) (c : ℂ) (δ : ℝ) (u : ℂ) : ℝ := f (c + (δ : ℂ) * u) * tile u

theorem contDiff_zoomed {f : ℂ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (c : ℂ) (δ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (zoomed f c δ) :=
  (hf.comp (contDiff_const.add (contDiff_const.mul contDiff_id))).mul contDiff_tile

theorem exists_zoomed_bound {f : ℂ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f) :
    ∃ B : ℝ, 0 < B ∧ ∀ (c : ℂ) (δ : ℝ), 0 < δ → δ ≤ 1 → ∀ k ≤ 3, ∀ z,
      ‖iteratedFDeriv ℝ k (zoomed f c δ) z‖ ≤ B := by
  obtain ⟨C, hC0, hC⟩ := exists_deriv_bound hf hc
  obtain ⟨T, hT0, hT⟩ := exists_deriv_bound contDiff_tile tile_compact
  refine ⟨8 * (C * T) + 1, by positivity, fun c δ hδ hδ1 k hk z => ?_⟩
  let g : ℂ →L[ℝ] ℂ := δ • ContinuousLinearMap.id ℝ ℂ
  have hg : ‖g‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    simp only [g, smul_apply, ContinuousLinearMap.id_apply, norm_smul,
      Real.norm_eq_abs, abs_of_pos hδ]
    exact mul_le_mul_of_nonneg_right hδ1 (norm_nonneg x)
  have hs : ContDiff ℝ (⊤ : ℕ∞) fun u => f (c + u) := hf.comp (contDiff_const.add contDiff_id)
  have hin (i : ℕ) (hi : i ≤ 3) (x : ℂ) :
      ‖iteratedFDeriv ℝ i (fun u : ℂ => f (c + (δ : ℂ) * u)) x‖ ≤ C := by
    have he : (fun u : ℂ => f (c + (δ : ℂ) * u)) = (fun u => f (c + u)) ∘ g := by
      funext u; simp [g]
    rw [he, g.iteratedFDeriv_comp_right hs x (by exact_mod_cast le_top),
      iteratedFDeriv_comp_add_left]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    calc _ ≤ C * 1 := mul_le_mul (hC i hi _)
          (by rw [Finset.prod_const]; exact pow_le_one₀ (norm_nonneg _) hg)
          (Finset.prod_nonneg fun _ _ => norm_nonneg _) hC0
      _ = C := mul_one C
  have h1 := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (N := ((⊤ : ℕ∞) : WithTop ℕ∞))
    (hf.comp (contDiff_const.add (contDiff_const.mul contDiff_id)) :
      ContDiff ℝ (⊤ : ℕ∞) fun u : ℂ => f (c + (δ : ℂ) * u))
    contDiff_tile z (n := k) (by exact_mod_cast le_top)
  refine h1.trans ?_
  calc _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (C * T) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' := Finset.mem_range.1 hi
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (hin i (by omega) z) (hT _ (by omega) z)
          (norm_nonneg _) hC0) (Nat.cast_nonneg _)
    _ = (2 : ℝ) ^ k * (C * T) := by
        rw [← Finset.sum_mul]
        congr 1
        exact_mod_cast Nat.sum_range_choose k
    _ ≤ (2 : ℝ) ^ 3 * (C * T) := mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) hk) (by positivity)
    _ ≤ _ := by linarith

end CriticalFK.P200
