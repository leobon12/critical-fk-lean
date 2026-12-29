import CriticalFK.P1832Start
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! P1888, analysis: numbers in [0,1) whose counts in every interval are those of the uniform law spread like it. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical
namespace CriticalFK.P1888

/-- Number of the X i below u. -/
def below {N : ℕ} (X : Fin N → ℝ) (u : ℝ) : ℝ := ((Finset.univ.filter fun i => X i < u).card : ℝ)

theorem sum_cells {N M : ℕ} (hM : 0 < M) (X : Fin N → ℝ) (h0 : ∀ i, 0 ≤ X i) (h1 : ∀ i, X i < 1) {g : ℝ → ℝ} {η : ℝ}
    (hg : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |x - y| ≤ 1 / M → |g x - g y| ≤ η) :
    |∑ i, g (X i) - ∑ k ∈ Finset.range M, (below X ((k + 1 : ℕ) / M) - below X ((k : ℕ) / M)) * g ((k : ℕ) / M)| ≤ N * η := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  let c : Fin N → ℕ := fun i => ⌊X i * M⌋₊
  have hc : ∀ i, c i ∈ Finset.range M := fun i => by
    rw [Finset.mem_range, Nat.floor_lt (mul_nonneg (h0 i) hM'.le)]
    nlinarith [h1 i]
  have hc' : ∀ i k, c i = k ↔ (k : ℝ) / M ≤ X i ∧ X i < ((k + 1 : ℕ) : ℝ) / M := fun i k => by
    rw [Nat.floor_eq_iff (mul_nonneg (h0 i) hM'.le), div_le_iff₀ hM', lt_div_iff₀ hM']; push_cast; rfl
  have hn : ∀ k : ℕ, below X ((k + 1 : ℕ) / M) - below X ((k : ℕ) / M) = ((Finset.univ.filter fun i => c i = k).card : ℝ) := by
    intro k
    have hle : ((k : ℕ) : ℝ) / M ≤ ((k + 1 : ℕ) : ℝ) / M := by gcongr; exact Nat.le_succ k
    have e : (Finset.univ.filter fun i => X i < ((k + 1 : ℕ) : ℝ) / M) =
        (Finset.univ.filter fun i => X i < ((k : ℕ) : ℝ) / M) ∪ Finset.univ.filter fun i => c i = k := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, hc']
      constructor
      · intro h
        rcases lt_or_ge (X i) ((k : ℝ) / M) with h2 | h2
        exacts [.inl h2, .inr ⟨h2, h⟩]
      · rintro (h | h)
        exacts [h.trans_le hle, h.2]
    unfold below
    rw [e, Finset.card_union_of_disjoint]
    · push_cast; ring
    · refine Finset.disjoint_left.2 fun i a b => ?_
      have a := (Finset.mem_filter.1 a).2
      have b := ((hc' i k).1 (Finset.mem_filter.1 b).2).1
      linarith
  have h2 : ∑ k ∈ Finset.range M, (below X ((k + 1 : ℕ) / M) - below X ((k : ℕ) / M)) * g ((k : ℕ) / M) =
      ∑ i, g ((c i : ℝ) / M) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := c) (t := Finset.range M) fun i _ => hc i]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hn, Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2], Finset.sum_const, nsmul_eq_mul]
  rw [h2, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ η fun i _ => ?_).trans (by simp)
  obtain ⟨a, b⟩ := (hc' i (c i)).1 rfl
  have b' : X i < (c i : ℝ) / M + 1 / M := by rw [← add_div]; exact_mod_cast b
  have h3 : (0 : ℝ) ≤ (c i : ℝ) / M := by positivity
  exact hg _ ⟨h0 i, (h1 i).le⟩ _ ⟨h3, a.trans (h1 i).le⟩ (by rw [abs_of_nonneg (by linarith)]; linarith)

theorem integral_cells {M : ℕ} (hM : 0 < M) {g : ℝ → ℝ} (hc : Continuous g) {η : ℝ}
    (hg : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |x - y| ≤ 1 / M → |g x - g y| ≤ η) :
    |(∫ t in (0 : ℝ)..1, g t) - ∑ k ∈ Finset.range M, 1 / M * g ((k : ℕ) / M)| ≤ η := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have h1 := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := g) (a := fun k : ℕ => (k : ℝ) / M) (n := M)
    fun k _ => hc.intervalIntegrable _ _
  simp only [Nat.cast_zero, zero_div, div_self hM'.ne'] at h1
  rw [← h1, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (1 / M * η) fun k hk => ?_).trans ?_)
  · have hk' : (k : ℝ) + 1 ≤ M := by exact_mod_cast Finset.mem_range.1 hk
    have hw : ((k + 1 : ℕ) : ℝ) / M - (k : ℝ) / M = 1 / M := by push_cast; ring
    have hle : (k : ℝ) / M ≤ ((k + 1 : ℕ) : ℝ) / M := by gcongr; exact Nat.le_succ k
    have e : (1 / M * g ((k : ℕ) / M) : ℝ) = ∫ _ in ((k : ℝ) / M)..(((k + 1 : ℕ) : ℝ) / M), g ((k : ℕ) / M) := by
      rw [intervalIntegral.integral_const, hw, smul_eq_mul]
    rw [e, ← intervalIntegral.integral_sub (hc.intervalIntegrable _ _) intervalIntegrable_const]
    have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (k : ℝ) / M) (b := ((k + 1 : ℕ) : ℝ) / M) (C := η)
      (f := fun t => g t - g ((k : ℕ) / M)) (fun t ht => ?_)
    · rw [hw, abs_of_pos (by positivity), mul_comm] at h2; exact h2
    · rw [uIoc_of_le hle] at ht
      have h3 : (0 : ℝ) ≤ (k : ℝ) / M := by positivity
      have h4 : ((k + 1 : ℕ) : ℝ) / M ≤ 1 := by rw [div_le_one hM']; exact_mod_cast hk'
      exact hg _ ⟨h3.trans ht.1.le, ht.2.trans h4⟩ _ ⟨h3, hle.trans h4⟩ (by rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.2])
  · rw [Finset.card_range, nsmul_eq_mul]; field_simp; exact le_rfl

/-- **Counts give means.** -/
theorem mean_limit {N : ℕ → ℕ} {X : ∀ j, Fin (N j) → ℝ} (h01 : ∀ᶠ j in atTop, ∀ i, 0 ≤ X j i ∧ X j i < 1) (hN : ∀ᶠ j in atTop, 0 < N j)
    (hX : ∀ u ∈ Icc (0 : ℝ) 1, Tendsto (fun j => below (X j) u / N j) atTop (𝓝 u)) {g : ℝ → ℝ} (hg : Continuous g) :
    Tendsto (fun j => (N j : ℝ)⁻¹ * ∑ i, g (X j i)) atTop (𝓝 (∫ t in (0 : ℝ)..1, g t)) := by
  rw [Metric.tendsto_atTop']
  suffices h : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, dist ((N j : ℝ)⁻¹ * ∑ i, g (X j i)) (∫ t in (0 : ℝ)..1, g t) < ε by
    intro ε hε
    obtain ⟨n, hn⟩ := eventually_atTop.1 (h ε hε)
    exact ⟨n, fun k hk => hn k (le_of_lt hk)⟩
  intro ε hε
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1 (isCompact_Icc.uniformContinuousOn_of_continuous
    (hg.continuousOn (s := Icc (0 : ℝ) 1))) (ε / 4) (by positivity)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  set M := m + 1 with hMd
  have hM : 0 < M := Nat.succ_pos m
  have hw : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |x - y| ≤ 1 / (M : ℕ) → |g x - g y| ≤ ε / 4 := fun x hx y hy h =>
    (hu x hx y hy (by rw [Real.dist_eq]; refine h.trans_lt ?_; rw [hMd]; push_cast; exact hm)).le
  have hi := integral_cells hM hg hw
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hs : Tendsto (fun j => ∑ k ∈ Finset.range M, (below (X j) ((k + 1 : ℕ) / M) / N j - below (X j) ((k : ℕ) / M) / N j) * g ((k : ℕ) / M))
      atTop (𝓝 (∑ k ∈ Finset.range M, 1 / M * g ((k : ℕ) / M))) := by
    refine tendsto_finsetSum _ fun k hk => Tendsto.mul_const _ ?_
    have hk' : (k : ℝ) + 1 ≤ M := by exact_mod_cast Finset.mem_range.1 hk
    have h1 := (hX (((k + 1 : ℕ) : ℝ) / M) ⟨by positivity, by rw [div_le_one hM']; exact_mod_cast hk'⟩).sub
      (hX ((k : ℝ) / M) ⟨by positivity, by rw [div_le_one hM']; linarith⟩)
    rwa [show ((k + 1 : ℕ) : ℝ) / M - (k : ℝ) / M = 1 / M by push_cast; ring] at h1
  filter_upwards [h01, hN, Metric.tendsto_nhds.1 hs (ε / 4) (by positivity)] with j a b c
  have hb : (0 : ℝ) < N j := by exact_mod_cast b
  have h1 := sum_cells hM (X j) (fun i => (a i).1) (fun i => (a i).2) hw
  set S := ∑ i, g (X j i)
  set T := ∑ k ∈ Finset.range M, (below (X j) ((k + 1 : ℕ) / M) - below (X j) ((k : ℕ) / M)) * g ((k : ℕ) / M) with hT
  have h2 : ∑ k ∈ Finset.range M, (below (X j) ((k + 1 : ℕ) / M) / N j - below (X j) ((k : ℕ) / M) / N j) * g ((k : ℕ) / M) =
      (N j : ℝ)⁻¹ * T := by
    rw [hT, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
  rw [h2, Real.dist_eq] at c
  have h3 : |(N j : ℝ)⁻¹ * S - (N j : ℝ)⁻¹ * T| ≤ ε / 4 := by
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hb), inv_mul_le_iff₀ hb]; exact h1
  rw [Real.dist_eq]
  rw [abs_le] at h3 hi
  rw [abs_lt] at c ⊢
  constructor <;> linarith [h3.1, h3.2, hi.1, hi.2, c.1, c.2]

/-- Counts of base slots, two for every outer one up to o(P). -/
theorem slots_spread {N O : ℕ → ℕ} {B : ∀ j, Fin (N j) → ℕ} {P : ℕ → ℝ} {ρ : ℝ} (hP : Tendsto P atTop atTop) (hρ : 0 < ρ)
    (hO : Tendsto (fun j => (O j : ℝ) / P j) atTop (𝓝 ρ)) (hB : ∀ᶠ j in atTop, ∀ i, B j i < O j)
    (hS : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ hi ≤ O j, |((Finset.univ.filter fun i => B j i < hi).card : ℝ) - 2 * hi| < ε * P j) :
    (∀ᶠ j in atTop, 0 < N j) ∧ ∀ g : ℝ → ℝ, Continuous g →
      Tendsto (fun j => (N j : ℝ)⁻¹ * ∑ i, g ((B j i : ℝ) / O j)) atTop (𝓝 (∫ t in (0 : ℝ)..1, g t)) := by
  have hP0 := hP.eventually_gt_atTop 0
  have hOp : ∀ᶠ j in atTop, 0 < O j := by
    filter_upwards [hO.eventually_const_lt hρ, hP0] with j a b
    rw [lt_div_iff₀ b, zero_mul] at a; exact_mod_cast a
  -- the count below the fraction u
  have hu : ∀ u ∈ Icc (0 : ℝ) 1, Tendsto (fun j => below (fun i => (B j i : ℝ) / O j) u / P j) atTop (𝓝 (2 * ρ * u)) := by
    intro u hu
    have h1 : Tendsto (fun j => (⌈u * O j⌉₊ : ℝ) / P j) atTop (𝓝 (ρ * u)) := by
      have h2 : Tendsto (fun j => (O j : ℝ) / P j * u) atTop (𝓝 (ρ * u)) := hO.mul_const u
      have h3 : Tendsto (fun j => (O j : ℝ) / P j * u + 1 / P j) atTop (𝓝 (ρ * u + 0)) :=
        h2.add (hP.const_div_atTop 1)
      rw [add_zero] at h3
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h2 h3 ?_ ?_
      · filter_upwards [hP0] with j hj
        rw [div_mul_eq_mul_div, mul_comm]; gcongr; exact Nat.le_ceil _
      · filter_upwards [hP0] with j hj
        rw [div_mul_eq_mul_div, mul_comm (O j : ℝ) u, ← add_div]; gcongr
        exact (Nat.ceil_lt_add_one (mul_nonneg hu.1 (Nat.cast_nonneg _))).le
    have h4 := h1.const_mul 2
    rw [show 2 * (ρ * u) = 2 * ρ * u by ring] at h4
    refine h4.congr_dist ?_
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hS ε hε, hP0, hOp] with j a b c
    have hc : (0 : ℝ) < O j := by exact_mod_cast c
    have e : below (fun i => (B j i : ℝ) / O j) u = ((Finset.univ.filter fun i => B j i < ⌈u * O j⌉₊).card : ℝ) := by
      unfold below
      congr 2; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.lt_ceil, div_lt_iff₀ hc]
    have h5 := a ⌈u * O j⌉₊ (Nat.ceil_le.2 (mul_le_of_le_one_left hc.le hu.2))
    rw [← e] at h5
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, Real.dist_eq, abs_sub_comm, mul_div_assoc', ← sub_div, abs_div, abs_of_pos b,
      div_lt_iff₀ b]
    exact h5
  have hone : ∀ᶠ j in atTop, below (fun i => (B j i : ℝ) / O j) 1 = N j := by
    filter_upwards [hB, hOp] with j a b
    have hb : (0 : ℝ) < O j := by exact_mod_cast b
    unfold below
    rw [Finset.filter_true_of_mem fun i _ => by rw [div_lt_one hb]; exact_mod_cast a i]
    simp
  have hN : Tendsto (fun j => (N j : ℝ) / P j) atTop (𝓝 (2 * ρ)) := by
    have := hu 1 ⟨zero_le_one, le_rfl⟩
    rw [mul_one] at this
    exact this.congr' (hone.mono fun j h => by dsimp only; rw [h])
  have hNp : ∀ᶠ j in atTop, 0 < N j := by
    filter_upwards [hN.eventually_const_lt (show 0 < 2 * ρ by positivity), hP0] with j a b
    rw [lt_div_iff₀ b, zero_mul] at a; exact_mod_cast a
  refine ⟨hNp, fun g hg => mean_limit ?_ hNp (fun u h => ?_) hg⟩
  · filter_upwards [hB, hOp] with j a b i
    have hb : (0 : ℝ) < O j := by exact_mod_cast b
    exact ⟨by positivity, by rw [div_lt_one hb]; exact_mod_cast a i⟩
  · have h1 := (hu u h).div hN (by positivity)
    rw [mul_div_cancel_left₀ _ (show 2 * ρ ≠ 0 by positivity)] at h1
    refine h1.congr' ?_
    filter_upwards [hP0] with j hj
    exact div_div_div_cancel_right₀ hj.ne' _ _

end CriticalFK.P1888
#print axioms CriticalFK.P1888.slots_spread
