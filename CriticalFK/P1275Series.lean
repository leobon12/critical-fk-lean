import CriticalFK.P653Plan

/-! P1275: a budget with positive coefficients has finite total mass (`P653.Gap7`). -/
open scoped ENNReal
namespace CriticalFK.P1275
open P653

/-- A positive multiple bounded by a finite value has a finite factor. -/
theorem ne_top_of_mul_le {k x y : ℝ≥0∞} (hk : 0 < k) (h : k * x ≤ y) (hy : y ≠ ⊤) :
    x ≠ ⊤ := by
  rintro rfl
  rw [ENNReal.mul_top hk.ne'] at h
  exact hy (top_le_iff.mp h)

/-- Termwise version for series. -/
theorem tsum_ne_top_of_mul_le {k : ℝ≥0∞} {x y : ℕ → ℝ≥0∞} (hk : 0 < k)
    (h : ∀ d, k * x d ≤ y d) (hy : (∑' d, y d) ≠ ⊤) : (∑' d, x d) ≠ ⊤ :=
  ne_top_of_mul_le hk (ENNReal.tsum_mul_left.symm.trans_le (ENNReal.tsum_le_tsum h)) hy

/-- The telescoped first inequality of the budget. -/
theorem telescope {c : ℝ≥0∞} {m t : ℕ → ℝ≥0∞} (h : ∀ d, m (d + 1) + c * t d ≤ m d) (N : ℕ) :
    m N + ∑ d ∈ Finset.range N, c * t d ≤ m 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    calc m (N + 1) + ∑ d ∈ Finset.range (N + 1), c * t d
        = (m (N + 1) + c * t N) + ∑ d ∈ Finset.range N, c * t d := by
          rw [Finset.sum_range_succ]; ring
      _ ≤ m N + ∑ d ∈ Finset.range N, c * t d := by gcongr; exact h N
      _ ≤ m 0 := ih

theorem Gap7_of : CriticalFK.P653.Gap7 := by
  intro c η ρ τ hc _ hη _ hρ _ hτ _ m t f e i ⟨h0, h⟩
  have ht : (∑' d, t d) ≠ ⊤ := by
    refine ne_top_of_mul_le (y := 1) hc ?_ ENNReal.one_ne_top
    rw [← ENNReal.tsum_mul_left, ENNReal.tsum_eq_iSup_nat]
    exact iSup_le fun N => le_add_self.trans ((telescope (fun d => (h d).1) N).trans h0.le)
  have hi : (∑' d, i d) ≠ ⊤ := tsum_ne_top_of_mul_le hη (fun d => (h d).2.2.1) ht
  have hf : (∑' d, f d) ≠ ⊤ := tsum_ne_top_of_mul_le hτ (fun d => (h d).2.2.2.2) ht
  have hf' : (∑' d, f (d + 1)) ≠ ⊤ :=
    ne_top_of_le_ne_top hf (ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective 1) f)
  have he : (∑' d, e d) ≠ ⊤ := tsum_ne_top_of_mul_le hρ (fun d => (h d).2.2.2.1) hf'
  rw [tsum_congr fun d => (h d).2.1, ENNReal.tsum_add]
  exact ENNReal.add_ne_top.mpr ⟨he, hi⟩

end CriticalFK.P1275
#print axioms CriticalFK.P1275.Gap7_of
