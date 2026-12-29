import CriticalFK.P102Poisson
import CriticalFK.P102Intensity

/-! The centred sum of the jumps of one sign in the `n`-th annulus is
geometrically small, uniformly on `[0,T]`: Chebyshev on a grid of about
`2^(n(r-1+β/4))` times, `β = 3-2r > 0`, and monotonicity between the times. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory CriticalFK.S05
open scoped ENNReal NNReal Classical
namespace CriticalFK.P102

theorem grid {X : ℝ → ℝ} {T a δ : ℝ} (hT : 0 < T) (ha : 0 ≤ a) {K : ℕ} (hK : 0 < K)
    (hX : MonotoneOn X (Icc 0 T))
    (h : ∀ k ∈ Finset.range (K + 1), |X (k * T / K) - k * T / K * a| < δ)
    {t : ℝ} (ht : t ∈ Icc 0 T) : |X t - t * a| ≤ δ + a * (T / K) := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  set k := ⌈t * K / T⌉₊ with hk
  have h1 : t ≤ k * T / K := by
    have := Nat.le_ceil (t * K / T)
    rw [div_le_iff₀ hT] at this
    rwa [le_div_iff₀ hK']
  have h2 : k ≤ K := by
    refine Nat.ceil_le.2 ?_
    rw [div_le_iff₀ hT]
    nlinarith [ht.2]
  have h3 : (k - 1 : ℕ) * T / K ≤ t := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · simpa [h0] using ht.1
    · have := Nat.ceil_lt_add_one (show 0 ≤ t * K / T from
        div_nonneg (mul_nonneg ht.1 hK'.le) hT.le)
      rw [← hk, ← sub_lt_iff_lt_add, lt_div_iff₀ hT] at this
      rw [div_le_iff₀ hK', Nat.cast_sub h0]
      simpa using this.le
  have h4 : (k : ℝ) * T / K ≤ (k - 1 : ℕ) * T / K + T / K := by
    have : (k : ℝ) ≤ (k - 1 : ℕ) + 1 := by
      exact_mod_cast (show k ≤ k - 1 + 1 by omega)
    rw [← add_div]
    gcongr
    nlinarith
  have h5 : (k : ℝ) * T / K ≤ T := by
    rw [div_le_iff₀ hK']
    have : (k : ℝ) ≤ K := by exact_mod_cast h2
    nlinarith
  have m1 := hX ht ⟨ht.1.trans h1, h5⟩ h1
  have m2 := hX ⟨by positivity, h3.trans ht.2⟩ ht h3
  have g1 := abs_lt.1 (h k (Finset.mem_range.2 (by omega)))
  have g2 := abs_lt.1 (h (k - 1) (Finset.mem_range.2 (by omega)))
  have d1 : ((k : ℝ) * T / K - t) * a ≤ T / K * a :=
    mul_le_mul_of_nonneg_right (by linarith) ha
  have d2 : (t - (k - 1 : ℕ) * T / K) * a ≤ T / K * a :=
    mul_le_mul_of_nonneg_right (by linarith) ha
  rw [abs_le]
  constructor <;> nlinarith [g1.1, g1.2, g2.1, g2.2]

theorem eps_rpow (n : ℕ) (s : ℝ) : eps n ^ s = ((1 / 2 : ℝ) ^ s) ^ n := by
  unfold eps
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
    ← Real.rpow_mul (by norm_num), mul_comm]

theorem eps_le_one (n : ℕ) : eps n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)

def gap (γ : ℝ) : ℝ := 3 - 2 * index γ
def ratio (γ : ℝ) : ℝ := (1 / 2 : ℝ) ^ (gap γ / 8)
def mass (b : Bool) (n : ℕ) (j : RawJumps) (t : ℝ) : ℝ :=
  (∫⁻ a, strip b n t a ∂MoT.pointMeasure j).toReal

theorem gap_pos {γ : ℝ} (h : Subcritical γ) : 0 < gap γ := by
  have := index_lt h; unfold gap; linarith

theorem half_rpow_lt {s : ℝ} (hs : 0 < s) : (1 / 2 : ℝ) ^ s < 1 :=
  Real.rpow_lt_one (by norm_num) (by norm_num) hs

theorem tail_one {γ : ℝ} (h : Subcritical γ) (b : Bool) (n : ℕ) {t δ : ℝ} (ht : 0 ≤ t)
    (hδ : 0 < δ) : stableJumpsLaw γ {j | δ ≤ |mass b n j t - t * rate γ b n|} ≤
      ENNReal.ofReal (eps n * (t * rate γ b n) / δ ^ 2) :=
  have hr := mul_nonneg ht (rate_nonneg h b n)
  tail (isPoisson γ) MoT.S04J0.measurable_pointMeasure.aemeasurable (measurable_strip b n t)
    hr (mul_nonneg (eps_pos n).le hr) hδ (lintegral_strip h b n ht) (lintegral_strip_sq h b n ht)

theorem ae_mass_monotone {γ : ℝ} (h : Subcritical γ) (b : Bool) {T : ℝ} (hT : 0 ≤ T) :
    ∀ᵐ j ∂stableJumpsLaw γ, ∀ n, MonotoneOn (mass b n j) (Icc 0 T) := by
  refine ae_all_iff.2 fun n => ?_
  have h1 := MoT.POIA.lintegral_lintegral (isPoisson γ) (measurable_strip b n T)
  rw [lintegral_strip h b n hT] at h1
  filter_upwards [ae_lt_top' (MoT.POIA.aemeasurable_lintegral (isPoisson γ)
    (measurable_strip b n T)) (by rw [h1]; exact ENNReal.ofReal_ne_top)] with j hj
  have hm : ∀ s t : ℝ, s ≤ t → ∫⁻ a, strip b n s a ∂MoT.pointMeasure j ≤
      ∫⁻ a, strip b n t a ∂MoT.pointMeasure j := by
    intro s t hst
    refine lintegral_mono fun a => ?_
    unfold strip
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (h1.trans hst) h2
    · exact zero_le
    · exact le_rfl
  intro s _ t ht hst
  exact ENNReal.toReal_mono (ne_top_of_le_ne_top hj.ne (hm t T ht.2)) (hm s t hst)

def gridSize (γ : ℝ) (n : ℕ) : ℕ := ⌈eps n ^ (-(index γ - 1 + gap γ / 4))⌉₊

theorem gridSize_pos (γ : ℝ) (n : ℕ) : 0 < gridSize γ n :=
  Nat.ceil_pos.2 (Real.rpow_pos_of_pos (eps_pos n) _)

theorem gridSize_le {γ : ℝ} (h : Subcritical γ) (n : ℕ) :
    ((gridSize γ n + 1 : ℕ) : ℝ) ≤ 3 * eps n ^ (-(index γ - 1 + gap γ / 4)) := by
  have h1 : 1 ≤ eps n ^ (-(index γ - 1 + gap γ / 4)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos (eps_pos n) (eps_le_one n)
      (by linarith [index_gt h, gap_pos h])
  have h2 := Nat.ceil_lt_add_one (show 0 ≤ eps n ^ (-(index γ - 1 + gap γ / 4)) by linarith)
  unfold gridSize
  push_cast
  linarith

def badSet (γ : ℝ) (b : Bool) (T : ℝ) (n : ℕ) : Set RawJumps :=
  ⋃ k ∈ Finset.range (gridSize γ n + 1), {j | eps n ^ (gap γ / 8) ≤
    |mass b n j (k * T / gridSize γ n) - k * T / gridSize γ n * rate γ b n|}

theorem badSet_le {γ : ℝ} (h : Subcritical γ) (b : Bool) {T : ℝ} (hT : 0 < T) (n : ℕ) :
    stableJumpsLaw γ (badSet γ b T n) ≤
      ENNReal.ofReal (3 * T * rateA γ b * ((1 / 2 : ℝ) ^ (gap γ / 2)) ^ n) := by
  have hK : (0 : ℝ) < gridSize γ n := by exact_mod_cast gridSize_pos γ n
  have hx := eps_pos n
  have hr := rate_nonneg h b n
  have hd : 0 < eps n ^ (gap γ / 8) := Real.rpow_pos_of_pos hx _
  have h1 : ∀ k ∈ Finset.range (gridSize γ n + 1),
      stableJumpsLaw γ {j | eps n ^ (gap γ / 8) ≤
        |mass b n j (k * T / gridSize γ n) - k * T / gridSize γ n * rate γ b n|} ≤
      ENNReal.ofReal (eps n * (T * rate γ b n) / (eps n ^ (gap γ / 8)) ^ 2) := by
    intro k hk
    refine (tail_one h b n (by positivity) hd).trans (ENNReal.ofReal_le_ofReal ?_)
    have : (k : ℝ) * T / gridSize γ n ≤ T := by
      rw [div_le_iff₀ hK]
      have : (k : ℝ) ≤ gridSize γ n := by
        exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      nlinarith
    gcongr
  refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum h1).trans ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hq : 0 ≤ eps n * (T * rate γ b n) / (eps n ^ (gap γ / 8)) ^ 2 := by positivity
  refine (mul_le_mul_of_nonneg_right (gridSize_le h n) hq).trans (le_of_eq ?_)
  rw [← eps_rpow, rate, ← Real.rpow_natCast, ← Real.rpow_mul hx.le,
    show ∀ y : ℝ, y / eps n ^ (gap γ / 8 * (2 : ℕ)) =
      y * eps n ^ (-(gap γ / 8 * (2 : ℕ))) from fun y => by
        rw [div_eq_mul_inv, ← Real.rpow_neg hx.le]]
  have e : eps n ^ (gap γ / 2) = eps n ^ (-(index γ - 1 + gap γ / 4)) *
      (eps n * eps n ^ (1 - index γ) * eps n ^ (-(gap γ / 8 * (2 : ℕ)))) := by
    rw [mul_comm (eps n), ← Real.rpow_add_one hx.ne', ← Real.rpow_add hx, ← Real.rpow_add hx]
    congr 1
    unfold gap
    push_cast
    ring
  rw [e]
  ring

/-- **Uniform smallness.** -/
theorem ae_osc {γ : ℝ} (h : Subcritical γ) (b : Bool) {T : ℝ} (hT : 0 < T) :
    ∀ᵐ j ∂stableJumpsLaw γ, ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T,
      |mass b n j t - t * rate γ b n| ≤ (1 + T * rateA γ b) * ratio γ ^ n := by
  have hg := gap_pos h
  have hsum : ∑' n, stableJumpsLaw γ (badSet γ b T n) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum (badSet_le h b hT))
    exact ((summable_geometric_of_lt_one (by positivity)
      (half_rpow_lt (by linarith))).mul_left _).tsum_ofReal_ne_top
  filter_upwards [ae_eventually_notMem hsum, ae_mass_monotone h b hT.le] with j hj hm
  filter_upwards [hj] with n hn t ht
  have hx := eps_pos n
  have hA := rateA_nonneg h b
  have hK : (0 : ℝ) < gridSize γ n := by exact_mod_cast gridSize_pos γ n
  have hgr : ∀ k ∈ Finset.range (gridSize γ n + 1),
      |mass b n j (k * T / gridSize γ n) - k * T / gridSize γ n * rate γ b n| <
        eps n ^ (gap γ / 8) := by
    intro k hk
    by_contra hc
    exact hn (mem_iUnion₂.2 ⟨k, hk, not_lt.1 hc⟩)
  refine (grid hT (rate_nonneg h b n) (gridSize_pos γ n) (hm n) hgr ht).trans ?_
  rw [ratio, ← eps_rpow, add_mul, one_mul]
  refine add_le_add_right ?_ _
  have h1 : T / gridSize γ n ≤ T * eps n ^ (index γ - 1 + gap γ / 4) := by
    rw [div_le_iff₀ hK, mul_assoc]
    refine le_mul_of_one_le_right hT.le ?_
    have := Nat.le_ceil (eps n ^ (-(index γ - 1 + gap γ / 4)))
    calc (1 : ℝ) = eps n ^ (index γ - 1 + gap γ / 4) * eps n ^ (-(index γ - 1 + gap γ / 4)) := by
          rw [← Real.rpow_add hx]; simp
      _ ≤ _ := by gcongr; exact this
  calc rate γ b n * (T / gridSize γ n)
      ≤ rate γ b n * (T * eps n ^ (index γ - 1 + gap γ / 4)) :=
        mul_le_mul_of_nonneg_left h1 (rate_nonneg h b n)
    _ = T * rateA γ b * eps n ^ (gap γ / 4) := by
        have e : eps n ^ (gap γ / 4) =
            eps n ^ (1 - index γ) * eps n ^ (index γ - 1 + gap γ / 4) := by
          rw [← Real.rpow_add hx]; congr 1; ring
        rw [e, rate]
        ring
    _ ≤ T * rateA γ b * eps n ^ (gap γ / 8) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact Real.rpow_le_rpow_of_exponent_ge hx (eps_le_one n) (by linarith)

end CriticalFK.P102
