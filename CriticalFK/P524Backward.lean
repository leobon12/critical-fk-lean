import CriticalFK.I01StatementsOrdinaryQuantiles
import CriticalFK.P381Growth
import CriticalFK.P381Scales

/-! Deterministic parts of the backward-limit majority argument. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
namespace CriticalFK.P524

/-- Long successful runs give all the finite strings of adjacent bounds. -/
theorem runs_adjacent {a : ℕ → ℝ} {τ : ℕ → Measure ℝ≥0∞}
    {ε σ M d slack : ℝ} {m : ℕ} {j : ℕ → ℕ}
    (h : ∀ i : ℕ, ∀ᶠ k in atTop, i ≤ j k ∧
      S18.ScaleTest a τ ε σ M d slack m (j k - i)) :
    ∀ i : ℕ, ∀ᶠ k in atTop, ∀ l ≤ i,
      l < j k ∧ M⁻¹ ≤ a (j k - l) / a (j k - l - 1) ∧
        a (j k - l) / a (j k - l - 1) ≤ M := by
  intro i
  induction i with
  | zero =>
    filter_upwards [h 0] with k hk l hl
    have hl0 : l = 0 := by omega
    subst l
    exact ⟨by have := hk.2.2.1; omega, hk.2.2.2.1.le, hk.2.2.2.2.1.le⟩
  | succ i ih =>
    filter_upwards [ih, h (i + 1)] with k hk hk' l hl
    rcases Nat.le_succ_iff_eq_or_le.1 hl with rfl | hl
    · exact ⟨by have := hk'.2.2.1; omega, hk'.2.2.2.1.le, hk'.2.2.2.2.1.le⟩
    · exact hk l hl

/-- Diagonal compactness supplies a positive backward limit of every long run. -/
theorem backward_limit_exists {a : ℕ → ℝ} {τ : ℕ → Measure ℝ≥0∞}
    {ε ξ σ M d slack : ℝ} {m : ℕ} {j : ℕ → ℕ}
    (ha : ∀ n, 0 < a n) (hM : 1 < M) (hj : Tendsto j atTop atTop)
    (h : ∀ i : ℕ, ∀ᶠ k in atTop, i ≤ j k ∧
      S18.ScaleTest a τ ε σ M d slack m (j k - i)) :
    ∃ (s : ℕ → ℕ) (r : ℕ → ℝ), StrictMono s ∧ (∀ i, 0 < r i) ∧ r 0 = 1 ∧
      (∀ i, Tendsto (fun k => a (j (s k) - i) /
        (a (j (s k)) * S18.weight ξ i)) atTop (𝓝 (r i))) ∧
      r ∈ S18.BackwardLimits a ξ (S18.ScaleTest a τ ε σ M d slack m) := by
  obtain ⟨s, r, hs, h0, hr, hlim⟩ :=
    P381.E9_14_of a j ξ M ha hj hM (runs_adjacent h)
  exact ⟨s, r, hs, hr, h0, hlim, j ∘ s, hj.comp hs.tendsto_atTop,
    fun i => hs.tendsto_atTop.eventually (h i), hlim⟩

/-- Positivity is forced by the adjacent tests, rather than assumed for a limit. -/
theorem backward_positive {a : ℕ → ℝ} {τ : ℕ → Measure ℝ≥0∞}
    {ε ξ σ M d slack : ℝ} {m : ℕ} {r : ℕ → ℝ}
    (ha : ∀ n, 0 < a n) (hM : 1 < M)
    (hr : r ∈ S18.BackwardLimits a ξ (S18.ScaleTest a τ ε σ M d slack m)) :
    (∀ i, 0 < r i) ∧ r 0 = 1 := by
  obtain ⟨j, hj, hpass, hlim⟩ := hr
  obtain ⟨s, r', hs, hr', h0, hlim', -⟩ := backward_limit_exists ha hM hj hpass
  have heq : r' = r := funext fun i =>
    tendsto_nhds_unique (hlim' i) ((hlim i).comp hs.tendsto_atTop)
  exact heq ▸ ⟨hr', h0⟩

/-- Removing the two one-tenth tails leaves the required majority. -/
theorem majority_of_tails (r : ℕ → ℝ) (L : ℝ) (i N : ℕ)
    (hlo : (((Finset.Icc N (2 * N)).filter
      (fun l => r (i + l) ≤ r i / L)).card : ℝ) ≤ N / 10 + 1)
    (hhi : (((Finset.Icc N (2 * N)).filter
      (fun l => L * r i ≤ r (i + l))).card : ℝ) ≤ N / 10 + 1) :
    (4 : ℝ) * N / 5 - 2 ≤ ((Finset.Icc N (2 * N)).filter
      (fun l => r i / L < r (i + l) ∧ r (i + l) < L * r i)).card := by
  let S := Finset.Icc N (2 * N)
  let p := fun l => r i / L < r (i + l) ∧ r (i + l) < L * r i
  have hsub : S.filter (fun l => ¬ p l) ⊆
      S.filter (fun l => r (i + l) ≤ r i / L) ∪
      S.filter (fun l => L * r i ≤ r (i + l)) := by
    intro l hl
    simp only [Finset.mem_filter, Finset.mem_union] at hl ⊢
    by_cases h : r i / L < r (i + l)
    · exact Or.inr ⟨hl.1, le_of_not_gt (fun hh => hl.2 ⟨h, hh⟩)⟩
    · exact Or.inl ⟨hl.1, le_of_not_gt h⟩
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) p
  have hS : S.card = N + 1 := by simp [S, Nat.card_Icc]; omega
  rw [hS] at hsplit
  have hc : ((S.filter (fun l => ¬ p l)).card : ℝ) ≤
      (S.filter (fun l => r (i + l) ≤ r i / L)).card +
      (S.filter (fun l => L * r i ≤ r (i + l))).card := by exact_mod_cast hcard
  have hs : ((S.filter p).card : ℝ) + (S.filter (fun l => ¬ p l)).card = N + 1 := by
    exact_mod_cast hsplit
  change (4 : ℝ) * N / 5 - 2 ≤ (S.filter p).card
  dsimp only [S] at hc hs
  linarith

end CriticalFK.P524
