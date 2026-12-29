import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Sequences

/-! P526: a sequence of padded curves with an asymptotic modulus has a uniformly convergent
subsequence. -/
noncomputable section
open Filter Set Topology
namespace CriticalFK.P526

variable {X : Type} [MetricSpace X] [CompactSpace X]

omit [MetricSpace X] [CompactSpace X] in
/-- Curves which are constant outside their life intervals `[0, L k]`, `L k ≤ 1`. -/
theorem padded_min {f : ℝ → X} {L : ℝ} (hL : 0 ≤ L) (h0 : ∀ t ≤ 0, f t = f 0)
    (h1 : ∀ t ≥ L, f t = f L) (t : ℝ) : f t = f (max 0 (min t L)) := by
  rcases le_total t 0 with h | h
  · rw [min_eq_left (h.trans hL), max_eq_left h, h0 t h]
  · rcases le_total t L with h' | h'
    · rw [min_eq_left h', max_eq_right h]
    · rw [min_eq_right h', max_eq_right hL, h1 t h']

theorem clamp_mem {L : ℝ} (hL : 0 ≤ L) (t : ℝ) : max 0 (min t L) ∈ Icc 0 L :=
  ⟨le_max_left _ _, max_le hL (min_le_right _ _)⟩

theorem clamp_dist (L s t : ℝ) : |max 0 (min s L) - max 0 (min t L)| ≤ |s - t| := by
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)]

theorem ascoli (f : ℕ → C(ℝ, X)) (L : ℕ → ℝ) (hL : ∀ k, L k ∈ Icc (0:ℝ) 1)
    (h0 : ∀ k, ∀ t ≤ 0, f k t = f k 0) (h1 : ∀ k, ∀ t ≥ L k, f k t = f k (L k))
    (heq : ∀ ε > 0, ∃ δ > 0, ∀ᶠ k in atTop, ∀ s ∈ Icc 0 (L k), ∀ t ∈ Icc 0 (L k), |s - t| ≤ δ →
      dist (f k s) (f k t) < ε) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : C(ℝ, X), ∃ l : ℝ, Tendsto (fun k => L (φ k)) atTop (𝓝 l) ∧
      ∀ ε > 0, ∀ᶠ k in atTop, ∀ t, dist (f (φ k) t) (g t) < ε := by
  let F : ℕ → BoundedContinuousFunction unitInterval X := fun k =>
    BoundedContinuousFunction.mkOfCompact ⟨fun t => f k t, by fun_prop⟩
  have hF : ∀ k t, F k t = f k t := fun k t => rfl
  have heq' : ∀ ε > 0, ∃ δ > 0, ∀ᶠ k in atTop, ∀ s t : ℝ, |s - t| ≤ δ →
      dist (f k s) (f k t) < ε := by
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := heq ε hε
    refine ⟨δ, hδ, h.mono fun k hk s t hst => ?_⟩
    rw [padded_min (hL k).1 (h0 k) (h1 k) s, padded_min (hL k).1 (h0 k) (h1 k) t]
    exact hk _ (clamp_mem (hL k).1 s) _ (clamp_mem (hL k).1 t) ((clamp_dist _ s t).trans hst)
  have hequi : Equicontinuous ((↑) : range F → unitInterval → X) := by
    intro x
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := heq' ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp h
    have hfin : ∀ᶠ y in 𝓝 x, ∀ k ∈ Finset.range N, dist (F k x) (F k y) < ε := by
      rw [Finset.eventually_all]
      intro k _
      have h2 : Tendsto (fun y => dist (F k x) (F k y)) (𝓝 x) (𝓝 (dist (F k x) (F k x))) :=
        (continuous_const.dist (F k).continuous).tendsto x
      exact h2.eventually_lt_const (by rw [dist_self]; exact hε)
    have hnear : ∀ᶠ y in 𝓝 x, dist x y < δ := by
      have : Tendsto (fun y => dist x y) (𝓝 x) (𝓝 (dist x x)) :=
        (continuous_const.dist continuous_id).tendsto x
      exact this.eventually_lt_const (by rw [dist_self]; exact hδ)
    filter_upwards [hfin, hnear] with y hy hxy
    rintro ⟨_, k, rfl⟩
    by_cases hk : k < N
    · exact hy k (Finset.mem_range.mpr hk)
    · refine hN k (not_lt.mp hk) x y ?_
      rw [← Real.dist_eq]
      exact hxy.le
  have hcomp := BoundedContinuousFunction.arzela_ascoli (univ : Set X) isCompact_univ (range F)
    (fun _ _ _ => mem_univ _) hequi
  obtain ⟨G, _, φ, hφ, hG⟩ := hcomp.tendsto_subseq
    (x := F) (fun k => subset_closure (mem_range_self k))
  obtain ⟨l, _, ψ, hψ, hl⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).tendsto_subseq
    (x := fun k => L (φ k)) (fun k => hL (φ k))
  refine ⟨φ ∘ ψ, hφ.comp hψ, ⟨fun t => G (projIcc 0 1 zero_le_one t), by fun_prop⟩, l, hl, ?_⟩
  intro ε hε
  have hG' := (hG.comp hψ.tendsto_atTop)
  rw [Metric.tendsto_nhds] at hG'
  filter_upwards [hG' ε hε] with k hk t
  have e : f ((φ ∘ ψ) k) t = F ((φ ∘ ψ) k) (projIcc 0 1 zero_le_one t) := by
    rw [hF]
    rcases le_total t 0 with h | h
    · rw [projIcc_of_le_left _ h]; exact h0 _ t h
    · rcases le_total t 1 with h' | h'
      · rw [projIcc_of_mem _ ⟨h, h'⟩]
      · rw [projIcc_of_right_le _ h']
        exact (h1 _ t ((hL _).2.trans h')).trans (h1 _ 1 (hL _).2).symm
  rw [e]
  exact (BoundedContinuousFunction.dist_coe_le_dist _).trans_lt hk

end CriticalFK.P526
