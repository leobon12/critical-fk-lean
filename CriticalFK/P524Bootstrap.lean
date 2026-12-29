import CriticalFK.P524Backward
import CriticalFK.F11Records

/-! Deterministic first-failure argument, with the actual scale-test predicate
supplied at the final application. No probabilistic assertion is hidden here. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
namespace CriticalFK.P524

/-- Long initial runs and a successful retest after every long backward run
exclude arbitrarily late failures. The starts need only tend to infinity. -/
theorem no_first_failure (p : ℕ → Prop) (start : ℕ → ℕ)
    (hstart : Tendsto start atTop atTop)
    (initial : ∀ L : ℕ, ∀ᶠ n in atTop, ∀ l ≤ L, p (start n + l))
    (retest : ∀ j : ℕ → ℕ, Tendsto j atTop atTop →
      (∀ i : ℕ, ∀ᶠ n in atTop, i ≤ j n ∧ p (j n - i)) →
      ∃ᶠ n in atTop, p (j n + 1)) : ∀ᶠ n in atTop, p n := by
  classical
  by_contra h
  have hbad : ∀ N : ℕ, ∃ k ≥ N, ¬ p k := by
    rw [eventually_atTop] at h
    push Not at h
    exact h
  have hex (n : ℕ) : ∃ l : ℕ, ¬ p (start n + l) := by
    obtain ⟨k, hk, hkp⟩ := hbad (start n)
    exact ⟨k - start n, by simpa [Nat.add_sub_of_le hk] using hkp⟩
  let f : ℕ → ℕ := fun n => Nat.find (hex n)
  have hf (n) : ¬ p (start n + f n) := Nat.find_spec (hex n)
  have hpre (n l) (hl : l < f n) : p (start n + l) := by
    by_contra hh
    exact (not_le_of_gt hl) (Nat.find_min' (hex n) hh)
  have hlong : Tendsto f atTop atTop := by
    apply tendsto_atTop.2
    intro L
    filter_upwards [initial L] with n hn
    by_contra hle
    exact hf n (hn (f n) (by omega))
  let j : ℕ → ℕ := fun n => start n + f n - 1
  have hj : Tendsto j atTop atTop := by
    apply tendsto_atTop_mono' atTop _ hstart
    filter_upwards [hlong.eventually_ge_atTop 1] with n hn
    dsimp [j]
    omega
  have hrun (i : ℕ) : ∀ᶠ n in atTop, i ≤ j n ∧ p (j n - i) := by
    filter_upwards [hlong.eventually_ge_atTop (i + 1)] with n hn
    have heq : j n - i = start n + (f n - 1 - i) := by dsimp [j]; omega
    refine ⟨by dsimp [j]; omega, ?_⟩
    rw [heq]
    exact hpre n _ (by omega)
  obtain ⟨n, hn, hn'⟩ := ((retest j hj hrun).and_eventually
    (hlong.eventually_ge_atTop 1)).exists
  apply hf n
  simpa only [show j n + 1 = start n + f n by dsimp [j]; omega] using hn

theorem lowerGrowth_tendsto {a : ℕ → ℝ} {ξ : ℝ} (hξ : 0 < ξ)
    (hg : F11.LowerGrowth a ξ) : Tendsto a atTop atTop := by
  obtain ⟨c, hc, J, hJ⟩ := hg (ξ / 2) (by linarith) (by linarith)
  have hp : Tendsto (fun j : ℕ => (2 : ℝ) ^ ((ξ / 2) * j)) atTop atTop :=
    (tendsto_rpow_atTop_of_base_gt_one 2 (by norm_num)).comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by linarith))
  exact tendsto_atTop_mono' atTop (eventually_atTop.2 ⟨J, hJ⟩)
    (hp.const_mul_atTop hc)

/-- The uniform ratio conclusion of U9.6b bounds the backward ratios along
the convergent subsequence, with one constant for every fixed offset. -/
theorem bounded_backward_of_limit {a : ℕ → ℝ} {ξ L : ℝ}
    {j : ℕ → ℕ} {r : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (hlim : ∀ i : ℕ, Tendsto (fun k => a (j k - i) /
      (a (j k) * S18.weight ξ i)) atTop (𝓝 (r i)))
    (h0 : r 0 = 1) (hr : ∀ i, r i / r 0 ≤ L ^ 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ i : ℕ, ∀ᶠ k in atTop,
      a (j k - i) / a (j k) ≤ K * S18.weight ξ i := by
  refine ⟨L ^ 2 + 1, by positivity, fun i => ?_⟩
  have hi : r i < L ^ 2 + 1 := by simpa [h0] using (hr i).trans_lt (lt_add_one _)
  filter_upwards [(hlim i).eventually_lt_const hi] with k hk
  rw [div_lt_iff₀ (mul_pos (ha _) (P381.weight_pos ξ i))] at hk
  rw [div_le_iff₀ (ha _)]
  nlinarith

/-- If every sequence with bounded backward ratios retests, the comparison of
backward limits turns the actual three tests into an eventual assertion. -/
theorem bootstrap {a : ℕ → ℝ} {τ : ℕ → Measure ℝ≥0∞}
    {ε ξ σ M d slack : ℝ} {m : ℕ}
    (ha : ∀ n, 0 < a n) (hξ : 0 < ξ) (hM : 1 < M)
    (hg : F11.LowerGrowth a ξ)
    (hb : S18.U9_6b a ξ (S18.ScaleTest a τ ε σ M d slack m))
    (retest : ∀ j : ℕ → ℕ, Tendsto j atTop atTop →
      (∃ K : ℝ, 0 < K ∧ ∀ i : ℕ, ∀ᶠ k in atTop,
        a (j k - i) / a (j k) ≤ K * S18.weight ξ i) →
      ∀ r : ℤ, ∀ᶠ k in atTop,
        S18.ScaleTest a τ ε σ M d slack m (((j k : ℤ) - r).toNat)) :
    ∃ J, ∀ n ≥ J, S18.ScaleTest a τ ε σ M d slack m n := by
  obtain ⟨start, hs, hrec, -⟩ := F11.record_scales a hξ ha hg
  have hbound : ∃ K : ℝ, 0 < K ∧ ∀ i : ℕ, ∀ᶠ k in atTop,
      a (start k - i) / a (start k) ≤ K * S18.weight ξ i := by
    refine ⟨2, by norm_num, fun i => ?_⟩
    simpa [F11.shellWeight, S18.weight, two_mul] using
      hrec i (S18.weight ξ i) (P381.weight_pos ξ i)
  apply eventually_atTop.1
  apply no_first_failure _ start hs.tendsto_atTop
  · intro L
    induction L with
    | zero =>
      filter_upwards [retest start hs.tendsto_atTop hbound 0] with n hn l hl
      simpa only [show l = 0 by omega, Nat.add_zero, sub_zero, Int.toNat_natCast] using hn
    | succ L ih =>
      filter_upwards [ih, retest start hs.tendsto_atTop hbound (-(L + 1 : ℕ) : ℤ)]
        with n hn hn' l hl
      rcases Nat.le_succ_iff_eq_or_le.1 hl with rfl | hl
      · simpa only [sub_neg_eq_add, ← Nat.cast_add, Int.toNat_natCast] using hn'
      · exact hn l hl
  · intro j hj hrun
    obtain ⟨s, r, hs, hpos, h0, hlim, hr⟩ :=
      backward_limit_exists (ξ := ξ) ha hM hj hrun
    obtain ⟨L, -, hL⟩ := hb
    have hrat := (hL r hr).2.2.2
    have hbound := bounded_backward_of_limit ha hlim h0 (fun i => (hrat i 0).2)
    have hnext := retest (j ∘ s) (hj.comp hs.tendsto_atTop) hbound (-1)
    rw [frequently_atTop]
    intro N
    obtain ⟨k, hk, hkp⟩ := ((hs.tendsto_atTop.eventually_ge_atTop N).and hnext).exists
    refine ⟨s k, hk, ?_⟩
    have heq : (((j (s k) : ℤ) - (-1)).toNat) = j (s k) + 1 := by omega
    simpa only [Function.comp_apply, heq] using hkp

end CriticalFK.P524
