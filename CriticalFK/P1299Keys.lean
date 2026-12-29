import CriticalFK.P1299Limit
import CriticalFK.P1299Cap

/-! From the reference law to the actual law: the shift bound passes through a likelihood which
is a function of the scales times an explicit Gaussian factor. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction
namespace CriticalFK.P1299

variable {A : Type} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]

/-- Exchange of a factor on the support of the test. -/
theorem swap_error (R : Measure A) [IsFiniteMeasure R] (S : Set A) {u a b : A → ℝ} {U M : ℝ}
    (hu : ∀ k, |u k| ≤ U) (h0 : ∀ k ∉ S, u k = 0) (ha : ∀ k, |a k| ≤ M) (hb : ∀ k, |b k| ≤ M) :
    |∫ k, a k * u k ∂R - ∫ k, b k * u k ∂R| ≤ U * ∫ k in S, |a k - b k| ∂R := by
  have hS : MeasurableSet S := S.to_countable.measurableSet
  have hi : ∀ {v : A → ℝ}, (∀ k, |v k| ≤ M) → Integrable (fun k => v k * u k) R := fun hv =>
    bdd_integrable R (C := M * U) fun k => by
      rw [abs_mul]
      exact mul_le_mul (hv k) (hu k) (abs_nonneg _) ((abs_nonneg _).trans (hv k))
  have hd : Integrable (fun k => |a k - b k|) R := bdd_integrable R (C := M + M) fun k => by
    rw [abs_abs]; exact (abs_sub _ _).trans (add_le_add (ha k) (hb k))
  rw [← integral_sub (hi ha) (hi hb), ← integral_const_mul, ← integral_indicator hS,
    ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((hd.const_mul U).indicator hS) (.of_forall fun k => ?_)
  by_cases hk : k ∈ S
  · rw [indicator_of_mem hk, ← sub_mul, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hu k) (norm_nonneg _)
  · rw [indicator_of_notMem hk, h0 k hk]; simp

theorem min_contract (x y : ℝ) {M N : ℝ} (h : N ≤ M) :
    |min x N - min y N| ≤ |min x M - min y M| := by
  have e : ∀ x, min x N = min (min x M) N := fun x => by rw [min_assoc, min_eq_right h]
  rw [e x, e y]
  exact (abs_min_sub_min_le_max _ _ _ _).trans (by simp)

theorem cap_min (α R : Measure A) {M N : ℝ} (hN : 0 ≤ N) (h : N ≤ M) (k : A) :
    (cap α R N k).toReal = min (cap α R M k).toReal N := by
  have e : cap α R N k = min (cap α R M k) (ENNReal.ofReal N) := by
    unfold cap
    rw [min_assoc, min_eq_right (ENNReal.ofReal_le_ofReal h)]
  have hf : cap α R M k ≠ ∞ := ((min_le_right _ _).trans_lt ENNReal.ofReal_lt_top).ne
  rw [e, ENNReal.toReal_min hf ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hN]

variable {ι : Type} [Fintype ι] {X : Type} [TopologicalSpace X] {s : X → ι → ℝ}
  {α R : ℕ → Measure A} {pair : ℕ → A → X × (ι → ℝ)} {w : ℕ → A → ℝ}

theorem key_shift (hs : Continuous s) [∀ j, IsFiniteMeasure (α j)] [∀ j, IsFiniteMeasure (R j)]
    (hw0 : ∀ j k, 0 ≤ w j k) (hw1 : ∀ j k, w j k ≤ 1)
    (hL : ∀ K > 0, ∀ M > 0, ∀ ε > 0, ∃ G : X →ᵇ ℝ, (∀ x, 0 ≤ G x) ∧ ∀ᶠ j in atTop,
      ∫ k in {k | pair j k ∈ tube s K}, |(cap (α j) (R j) M k).toReal -
        min (G (pair j k).1 * gaussRatio (s (pair j k).1) (pair j k).2) M| ∂R j ≤ ε)
    (hE : ∀ ε > 0, ∃ M > 0, ∀ᶠ j in atTop,
      (α j).real {k | ENNReal.ofReal M < α j {k} / R j {k}} ≤ ε)
    (hR : ∀ (h : ι → ℝ) (q : (X × (ι → ℝ)) →ᵇ ℝ) (K : ℝ),
      (∀ p : X × (ι → ℝ), (∃ i, K < |p.2 i|) → q p = 0) → Tendsto (fun j =>
        ∫ k, w j k * q (pair j k) ∂R j - ∫ k, w j k * (q ((pair j k).1, (pair j k).2 + h) *
          stdRatio h (pair j k).2) ∂R j) atTop (𝓝 0))
    {K : ℝ} (hK : 0 < K) (h : ι → ℝ) {q : X × (ι → ℝ) → ℝ} (hc : Continuous q)
    (h0 : ∀ p, 0 ≤ q p) (hq : ∀ p ∉ tube s K, q p = 0) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ p, q p ≤ C) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ j in atTop,
      ∫ k, w j k * (q ((pair j k).1, (pair j k).2 + h) *
        ratio (s (pair j k).1) h (pair j k).2) ∂α j ≤ ∫ k, w j k * q (pair j k) ∂α j + ε := by
  let L := K + ‖h‖
  have hL0 : 0 < L := by positivity
  let D := C * Real.exp (∑ i, L * L * |h i|)
  have hD0 : 0 ≤ D := by positivity
  let r : X × (ι → ℝ) → ℝ := fun p => q (p.1, p.2 + h) * ratio (s p.1) h p.2
  have hr0 : ∀ p, 0 ≤ r p := fun p => mul_nonneg (h0 _) (ratio_pos _ _ _).le
  have hrD : ∀ p, r p ≤ D := shifted_bound hK h h0 hq hC
  have hin : ∀ p : X × (ι → ℝ), q (p.1, p.2 + h) ≠ 0 → p ∈ tube s L := by
    intro p hp i
    have h1 : (p.1, p.2 + h) ∈ tube s K := by_contra fun hn => hp (hq _ hn)
    exact ⟨(inv_anti₀ hK (by simp [L])).trans (h1 i).1, (h1 i).2.1.trans (by simp [L]),
      shifted_abs i (h1 i).2.2⟩
  have hqL : ∀ p ∉ tube s L, q p = 0 := fun p hp =>
    hq p fun hn => hp (tube_mono s hK (by simp [L]) hn)
  have hrL : ∀ p ∉ tube s L, r p = 0 := fun p hp => by
    have : q (p.1, p.2 + h) = 0 := by_contra fun hn => hp (hin p hn)
    simp only [r, this, zero_mul]
  -- comparison of the two shift factors
  let E₁ := Real.exp (∑ i, L * L * |h i|)
  let E₂ := Real.exp (-∑ i, (2 * L * |h i| + h i ^ 2) / 2)
  have hE₁ : 1 ≤ E₁ := Real.one_le_exp (Finset.sum_nonneg fun i _ => by positivity)
  have hE₂ : E₂ ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (Finset.sum_nonneg fun i _ => by positivity))
  let c := E₂ / E₁
  have hc0 : 0 < c := div_pos (Real.exp_pos _) (Real.exp_pos _)
  have hc1 : c ≤ 1 := (div_le_one (Real.exp_pos _)).2 (hE₂.trans hE₁)
  have hcr : ∀ p : X × (ι → ℝ), p ∈ tube s L → c * ratio (s p.1) h p.2 ≤ stdRatio h p.2 := by
    intro p hp
    have a := ratio_le (h := h) hL0 (fun i => (hp i).1) fun i => (hp i).2.2
    calc c * ratio (s p.1) h p.2 ≤ c * E₁ := mul_le_mul_of_nonneg_left a hc0.le
      _ = E₂ := div_mul_cancel₀ _ (Real.exp_pos _).ne'
      _ ≤ _ := stdRatio_ge fun i => (hp i).2.2
  -- constants
  obtain ⟨N, hN, hEN⟩ := hE (ε / (4 * (D + 1))) (by positivity)
  let M := N / c
  have hM : 0 < M := div_pos hN hc0
  have hNM : N ≤ M := (le_div_iff₀ hc0).2 (mul_le_of_le_one_right hN.le hc1)
  let ε₁ := ε / (4 * (C + D + 1))
  have hε₁ : 0 < ε₁ := by positivity
  obtain ⟨G, hG0, hG⟩ := hL L hL0 M hM ε₁ hε₁
  -- the test for the reference law, with variances cut off from below
  let t : X → ι → ℝ := fun x i => max (s x i) L⁻¹
  have ht : Continuous t := continuous_pi fun i =>
    ((continuous_apply i).comp hs).max continuous_const
  have htp : ∀ x i, 0 < t x i := fun x i => (inv_pos.2 hL0).trans_le (le_max_right _ _)
  have hts : ∀ p ∈ tube s L, t p.1 = s p.1 := fun p hp => funext fun i => max_eq_left (hp i).1
  have hgc : Continuous fun p : X × (ι → ℝ) => gaussRatio (t p.1) p.2 := by
    unfold gaussRatio
    refine continuous_finsetProd _ fun i _ => ?_
    have a : Continuous fun p : X × (ι → ℝ) => t p.1 i :=
      (continuous_apply i).comp (ht.comp continuous_fst)
    have b : Continuous fun p : X × (ι → ℝ) => p.2 i := by fun_prop
    refine Continuous.div (Real.continuous_exp.comp (((b.pow 2).div_const 2).sub
      ((b.pow 2).div (continuous_const.mul a) fun p => ?_)))
      (Real.continuous_sqrt.comp (continuous_const.mul a)) fun p => ?_
    · have := htp p.1 i; positivity
    · have := htp p.1 i; positivity
  let ψ : ℝ → X × (ι → ℝ) → ℝ := fun m p => min (G p.1 * gaussRatio (s p.1) p.2) m
  have hψ0 : ∀ m ≥ 0, ∀ p, 0 ≤ ψ m p := fun m hm p =>
    le_min (mul_nonneg (hG0 _) (gaussRatio_nonneg _ _)) hm
  have hψ : ∀ m ≥ 0, ∀ p, |ψ m p| ≤ m := fun m hm p => by
    rw [abs_of_nonneg (hψ0 m hm p)]; exact min_le_right _ _
  let Q : X × (ι → ℝ) → ℝ := fun p => q p * ψ M p
  have hQe : ∀ p, Q p = q p * min (G p.1 * gaussRatio (t p.1) p.2) M := by
    intro p
    by_cases hp : p ∈ tube s L
    · simp only [Q, ψ, hts p hp]
    · simp only [Q, hqL p hp, zero_mul]
  have hQ0 : ∀ p, 0 ≤ Q p := fun p => mul_nonneg (h0 p) (hψ0 M hM.le p)
  have hQb : ∀ p, Q p ≤ C * M := fun p =>
    mul_le_mul (hC p) (min_le_right _ _) (hψ0 M hM.le p) hC0
  have hQc : Continuous Q := by
    have : Q = fun p => q p * min (G p.1 * gaussRatio (t p.1) p.2) M := funext hQe
    rw [this]
    exact hc.mul (((G.continuous.comp continuous_fst).mul hgc).min continuous_const)
  let Q' : (X × (ι → ℝ)) →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup Q hQc (C * M)
    fun p => by rw [Real.norm_of_nonneg (hQ0 p)]; exact hQb p
  have hR' := (Metric.tendsto_nhds.1 (hR h Q' K fun p ⟨i, hi⟩ => by
    have : q p = 0 := hq p fun hn => absurd (hn i).2.2 (not_le.2 hi)
    change q p * ψ M p = 0
    rw [this, zero_mul])) (ε / 4) (by positivity)
  -- pointwise comparison after the shift
  have hpt : ∀ p : X × (ι → ℝ), ψ N p * r p ≤ Q (p.1, p.2 + h) * stdRatio h p.2 := by
    intro p
    by_cases hp : q (p.1, p.2 + h) = 0
    · simp only [r, Q, hp, zero_mul, mul_zero, le_refl]
    have hpt := hin p hp
    have a : ψ N p * ratio (s p.1) h p.2 ≤ ψ M (p.1, p.2 + h) * stdRatio h p.2 := by
      simp only [ψ]
      rw [min_mul_of_nonneg _ _ (ratio_pos _ _ _).le, min_mul_of_nonneg _ _ (show 0 ≤ stdRatio h p.2 from (Real.exp_pos _).le),
        mul_assoc, mul_assoc, gaussRatio_shift]
      refine min_le_min le_rfl ?_
      calc N * ratio (s p.1) h p.2 = M * (c * ratio (s p.1) h p.2) := by
            simp only [M]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (hcr p hpt) hM.le
    calc ψ N p * r p = q (p.1, p.2 + h) * (ψ N p * ratio (s p.1) h p.2) := by simp only [r]; ring
      _ ≤ q (p.1, p.2 + h) * (ψ M (p.1, p.2 + h) * stdRatio h p.2) :=
          mul_le_mul_of_nonneg_left a (h0 _)
      _ = _ := by simp only [Q]; ring
  have hshb : ∀ p : X × (ι → ℝ), Q (p.1, p.2 + h) * stdRatio h p.2 ≤ C * M * Real.exp (∑ i, L * |h i|) := by
    intro p
    by_cases hp : q (p.1, p.2 + h) = 0
    · simp only [Q, hp, zero_mul]; positivity
    · exact mul_le_mul (hQb _) (stdRatio_le fun i => (hin p hp i).2.2) (Real.exp_pos _).le
        (by positivity)
  filter_upwards [hG, hEN, hR'] with j hG hEN hR'
  let S : Set A := {k | pair j k ∈ tube s L}
  let φ : ℝ → A → ℝ := fun m k => (cap (α j) (R j) m k).toReal
  have hφ : ∀ m ≥ 0, ∀ k, |φ m k| ≤ m := fun m hm k => by
    rw [abs_of_nonneg ENNReal.toReal_nonneg]; exact cap_toReal_le _ _ hm k
  let u : A → ℝ := fun k => w j k * q (pair j k)
  let v : A → ℝ := fun k => w j k * r (pair j k)
  have hu0 : ∀ k, 0 ≤ u k := fun k => mul_nonneg (hw0 j k) (h0 _)
  have hv0 : ∀ k, 0 ≤ v k := fun k => mul_nonneg (hw0 j k) (hr0 _)
  have huC : ∀ k, u k ≤ C := fun k => (mul_le_of_le_one_left (h0 _) (hw1 j k)).trans (hC _)
  have hvD : ∀ k, v k ≤ D := fun k => (mul_le_of_le_one_left (hr0 _) (hw1 j k)).trans (hrD _)
  have e1 : ∫ k, φ M k * u k ∂R j ≤ ∫ k, u k ∂α j := cap_integral_le hu0 huC M
  have e2 := swap_error (R j) S (u := u) (a := φ M) (b := fun k => ψ M (pair j k)) (U := C)
    (M := M) (fun k => by rw [abs_of_nonneg (hu0 k)]; exact huC k)
    (fun k hk => by simp only [u, hqL _ hk, mul_zero]) (hφ M hM.le) fun k => hψ M hM.le _
  have e3 : ∫ k, v k ∂α j ≤ ∫ k, φ N k * v k ∂R j + D * _ := integral_le_cap hv0 hvD N
  have e4 := swap_error (R j) S (u := v) (a := φ N) (b := fun k => ψ N (pair j k)) (U := D)
    (M := N) (fun k => by rw [abs_of_nonneg (hv0 k)]; exact hvD k)
    (fun k hk => by simp only [v, hrL _ hk, mul_zero]) (hφ N hN.le) fun k => hψ N hN.le _
  have i5 : ∀ m ≥ 0, Integrable (fun k => |φ m k - ψ m (pair j k)|) (R j) := fun m hm =>
    bdd_integrable _ (C := m + m) fun k => by
      rw [abs_abs]; exact (abs_sub _ _).trans (add_le_add (hφ m hm k) (hψ m hm _))
  have e5 : ∫ k in S, |φ N k - ψ N (pair j k)| ∂R j ≤ ε₁ := by
    refine (setIntegral_mono (i5 N hN.le).integrableOn (i5 M hM.le).integrableOn fun k => ?_).trans hG
    simp only [φ, ψ]
    rw [cap_min _ _ hN.le hNM k]
    have a : ∀ y, min (cap (α j) (R j) M k).toReal N = min (min (cap (α j) (R j) M k).toReal M) N ∧
        min y N = min (min y M) N := fun y =>
      ⟨by rw [min_assoc, min_eq_right hNM], by rw [min_assoc, min_eq_right hNM]⟩
    have b := min_contract (cap (α j) (R j) M k).toReal
      (G (pair j k).1 * gaussRatio (s (pair j k).1) (pair j k).2) hNM
    rwa [min_eq_left (cap_toReal_le _ _ hM.le k)] at b
  have e6 : ∫ k, ψ N (pair j k) * v k ∂R j ≤ ∫ k, w j k * (Q' ((pair j k).1, (pair j k).2 + h) *
      stdRatio h (pair j k).2) ∂R j := by
    refine integral_mono (bdd_integrable _ (C := N * D) fun k => ?_)
      (bdd_integrable _ (C := C * M * Real.exp (∑ i, L * |h i|)) fun k => ?_) fun k => ?_
    · rw [abs_mul, abs_of_nonneg (hv0 k)]
      exact mul_le_mul (hψ N hN.le _) (hvD k) (hv0 k) hN.le
    · have a : 0 ≤ Q ((pair j k).1, (pair j k).2 + h) * stdRatio h (pair j k).2 :=
        mul_nonneg (hQ0 _) (Real.exp_pos _).le
      change |w j k * (Q ((pair j k).1, (pair j k).2 + h) * stdRatio h (pair j k).2)| ≤ _
      rw [abs_of_nonneg (mul_nonneg (hw0 j k) a)]
      exact (mul_le_of_le_one_left a (hw1 j k)).trans (hshb _)
    · have a := mul_le_mul_of_nonneg_left (hpt (pair j k)) (hw0 j k)
      calc _ = w j k * (ψ N (pair j k) * r (pair j k)) := by simp only [v]; ring
        _ ≤ _ := a
  have e7 : ∫ k, ψ M (pair j k) * u k ∂R j = ∫ k, w j k * Q' (pair j k) ∂R j :=
    integral_congr_ae (.of_forall fun k => by
      change _ = w j k * (q (pair j k) * ψ M (pair j k))
      simp only [u]; ring)
  rw [Real.dist_eq, sub_zero] at hR'
  have f1 := (abs_lt.1 hR').1
  have f2 := (abs_le.1 e2).1
  have f3 := (abs_le.1 e4).2
  have f4 : C * ∫ k in S, |φ M k - ψ M (pair j k)| ∂R j ≤ C * ε₁ := mul_le_mul_of_nonneg_left hG hC0
  have f5 := mul_le_mul_of_nonneg_left e5 hD0
  have f6 := mul_le_mul_of_nonneg_left hEN hD0
  have f7 : D * (ε / (4 * (D + 1))) ≤ ε / 4 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have f8 : C * ε₁ + D * ε₁ ≤ ε / 4 := by
    simp only [ε₁]
    rw [← add_mul, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  change ∫ k, v k ∂α j ≤ ∫ k, u k ∂α j + ε
  linarith

#print axioms key_shift
end CriticalFK.P1299
