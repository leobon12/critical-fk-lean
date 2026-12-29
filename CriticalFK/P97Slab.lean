import CriticalFK.P97Edge

/-!
# P97: a small moment of the mass of the closed slab (clause 3 of U4.2-whitney)

Near the edge the moment is summed over the unit bands of the global barrier: Hölder between the
restricted moment, which grows like `e^y`, and the probability `e^{-y}` that the barrier fails.
Away from the edge one interior disk suffices.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.S03F1
open scoped ENNReal NNReal Classical

namespace CriticalFK.P97
open S04
open P95 (fold star_top)

/-- Hölder on a set, for a power `q = p / 4`. -/
theorem quarter_holder {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {F : Ω → ℝ≥0∞}
    (hF : Measurable F) (S : Set Ω) (p : ℝ) :
    ∫⁻ ω in S, F ω ^ (p / 4) ∂P ≤ P S ^ (3 / 4 : ℝ) * (∫⁻ ω in S, F ω ^ p ∂P) ^ (1 / 4 : ℝ) := by
  have h : (4 : ℝ).HolderConjugate (4 / 3) := by
    rw [Real.holderConjugate_iff]; constructor <;> norm_num
  have := holder_split (P := P.restrict S) (D := fun _ => 1) measurable_const
    (A := F) hF.aemeasurable h (p / 4)
  simpa [show (4 / 3 : ℝ)⁻¹ = 3 / 4 by norm_num] using this

theorem ae_barrier {C : ℝ} {m : ℕ} (hb : ∀ y : ℝ, 0 ≤ y → NullMeasurableSet (barrier y) pinnedLaw ∧
    pinnedLaw (barrier y)ᶜ ≤ ENNReal.ofReal (C * (1 + y) ^ m * Real.exp (-y))) :
    ∀ᵐ h ∂pinnedLaw, ∃ k : ℕ, h ∈ barrier (k : ℝ) := by
  rw [ae_iff]
  refine le_antisymm (ge_of_tendsto' (x := atTop) (b := pinnedLaw _)
    (f := fun k : ℕ => ENNReal.ofReal (C * (1 + (k : ℝ)) ^ m * Real.exp (-(k : ℝ)))) ?_
    fun k => ?_) zero_le
  · simpa using ENNReal.tendsto_ofReal (exp_poly_tendsto m C)
  · refine (measure_mono fun h hh => ?_).trans (hb k (Nat.cast_nonneg k)).2
    exact fun hk => hh ⟨k, hk⟩

theorem summable_exp_poly (k : ℕ) (C : ℝ) :
    Summable fun j : ℕ => C * ((1 + (j : ℝ)) ^ k * Real.exp (-(1 / 2) * j)) :=
  (summable_bands k (by norm_num)).mul_left C

/-- The small moment of the mass below height `1/8`. -/
theorem low_moment (hL : L4_3_barrier) {p γ₀ : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hγ₀ : 0 < γ₀)
    (H : LayerBound p γ₀) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ γ ∈ Ioo γ₀ 2,
      ∫⁻ h, halfAreaBelow γ h (boundaryLayer 3) ^ (p / 4) ∂pinnedLaw ≤ C := by
  obtain ⟨C, hC, m, hb⟩ := hL
  obtain ⟨K, k, T, hK, hT0, -, hE⟩ := layers_bound hp hγ₀ H
  set A : ℝ := K * T 3 + 1 with hA
  have hA0 : 1 ≤ A := by have := mul_nonneg hK.le (hT0 3); linarith
  set B : ℝ := Real.exp 1 * (C + 1) with hB
  have hB1 : 1 ≤ B := by
    have := Real.one_le_exp (zero_le_one' ℝ); rw [hB]; nlinarith
  set n := m + k
  let a : ℕ → ℝ := fun j => A * B * ((1 + (j : ℝ)) ^ n * Real.exp (-(1 / 2) * j))
  have ha : ∀ j, 0 ≤ a j := fun j => by positivity
  refine ⟨∑' j : ℕ, ENNReal.ofReal (a j), ?_, fun γ hγ => ?_⟩
  · rw [← ENNReal.ofReal_tsum_of_nonneg ha (summable_exp_poly n _)]
    exact ENNReal.ofReal_lt_top
  let R : ℕ → Set PlaneField := fun j => barrier (j : ℝ) \ {h | ∃ i : ℕ, i + 1 = j ∧ h ∈ barrier (i : ℝ)}
  have hF : Measurable fun h => halfAreaBelow γ h (boundaryLayer 3) :=
    (Measure.measurable_coe (measurableSet_layer 3)).comp (measurable_half γ)
  have hcov : ∀ᵐ h ∂pinnedLaw, h ∈ ⋃ j, R j := by
    filter_upwards [ae_barrier hb] with h hh
    refine mem_iUnion.2 ⟨Nat.find hh, Nat.find_spec hh, ?_⟩
    rintro ⟨i, hi, hi'⟩
    exact Nat.find_min hh (by omega) hi'
  have hR : ∀ j : ℕ, pinnedLaw (R j) ≤ ENNReal.ofReal (B * (1 + (j : ℝ)) ^ m * Real.exp (-(j : ℝ))) := by
    intro j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · refine prob_le_one.trans ?_
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by simpa using hB1)
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_lt hj
      rw [zero_add]
      refine (measure_mono (t := (barrier (i : ℝ))ᶜ) fun h hh hi => hh.2 ⟨i, rfl, hi⟩).trans
        ((hb i (Nat.cast_nonneg i)).2.trans (ENNReal.ofReal_le_ofReal ?_))
      have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      have e : Real.exp (-(i : ℝ)) = Real.exp 1 * Real.exp (-((i + 1 : ℕ) : ℝ)) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      rw [e, hB]
      calc C * (1 + (i : ℝ)) ^ m * (Real.exp 1 * Real.exp (-((i + 1 : ℕ) : ℝ)))
          ≤ (C + 1) * (1 + ((i + 1 : ℕ) : ℝ)) ^ m * (Real.exp 1 * Real.exp (-((i + 1 : ℕ) : ℝ))) := by
            gcongr
            · linarith
            · linarith
        _ = _ := by ring
  have hj : ∀ j : ℕ, ∫⁻ h in R j, halfAreaBelow γ h (boundaryLayer 3) ^ (p / 4) ∂pinnedLaw ≤
      ENNReal.ofReal (a j) := by
    intro j
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have h1 : (1 : ℝ) ≤ 1 + (j : ℝ) := by linarith
    have hE' : ∫⁻ h in R j, halfAreaBelow γ h (boundaryLayer 3) ^ p ∂pinnedLaw ≤
        ENNReal.ofReal (A * (1 + (j : ℝ)) ^ k * Real.exp j) := by
      refine (lintegral_mono_set sdiff_subset).trans ((hE 3 le_rfl γ hγ j hj0).trans ?_)
      refine ENNReal.ofReal_le_ofReal ?_
      calc _ = K * T 3 * (1 + (j : ℝ)) ^ k * Real.exp j := by ring
        _ ≤ _ := by gcongr; linarith
    refine (quarter_holder hF (R j) p).trans ((mul_le_mul'
      (ENNReal.rpow_le_rpow (hR j) (by norm_num))
      (ENNReal.rpow_le_rpow hE' (by norm_num))).trans ?_)
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have b1 : (1 : ℝ) ≤ B * (1 + (j : ℝ)) ^ m := one_le_mul_of_one_le_of_one_le hB1 (one_le_pow₀ h1)
    have b2 : (1 : ℝ) ≤ A * (1 + (j : ℝ)) ^ k := one_le_mul_of_one_le_of_one_le hA0 (one_le_pow₀ h1)
    rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le,
      Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul, ← Real.exp_mul]
    have c1 := Real.rpow_le_rpow_of_exponent_le b1 (show (3 / 4 : ℝ) ≤ 1 by norm_num)
    have c2 := Real.rpow_le_rpow_of_exponent_le b2 (show (1 / 4 : ℝ) ≤ 1 by norm_num)
    rw [Real.rpow_one] at c1 c2
    calc _ = ((B * (1 + (j : ℝ)) ^ m) ^ (3 / 4 : ℝ) * (A * (1 + (j : ℝ)) ^ k) ^ (1 / 4 : ℝ)) *
          (Real.exp (-(j : ℝ) * (3 / 4)) * Real.exp ((j : ℝ) * (1 / 4))) := by ring
      _ ≤ ((B * (1 + (j : ℝ)) ^ m) * (A * (1 + (j : ℝ)) ^ k)) *
          (Real.exp (-(j : ℝ) * (3 / 4)) * Real.exp ((j : ℝ) * (1 / 4))) := by gcongr
      _ = a j := by
          rw [← Real.exp_add, show -(j : ℝ) * (3 / 4) + (j : ℝ) * (1 / 4) = -(1 / 2) * j by ring]
          simp only [a, n, pow_add]; ring
  calc ∫⁻ h, halfAreaBelow γ h (boundaryLayer 3) ^ (p / 4) ∂pinnedLaw
      = ∫⁻ h in ⋃ j, R j, halfAreaBelow γ h (boundaryLayer 3) ^ (p / 4) ∂pinnedLaw := by
        rw [Measure.restrict_eq_self_of_ae_mem hcov]
    _ ≤ ∑' j, ∫⁻ h in R j, halfAreaBelow γ h (boundaryLayer 3) ^ (p / 4) ∂pinnedLaw :=
        lintegral_iUnion_le _ _
    _ ≤ _ := ENNReal.tsum_le_tsum hj

/-! ## The part away from the edge -/

theorem highDisk_le : ballW ⟨0, 2⟩ 2 ≤ hWin := by
  intro z hz
  have h1 : ‖z - ⟨0, 2⟩‖ < 2 := by simpa [dist_eq_norm] using Metric.mem_ball.1 hz
  have h3 := lt_of_le_of_lt (Complex.abs_im_le_norm (z - ⟨0, 2⟩)) h1
  rw [abs_lt] at h3
  show 0 < z.im
  have : (z - ⟨0, 2⟩ : ℂ).im = z.im - 2 := by simp
  linarith [h3.1]

theorem ker_pinned : Ker hWin pinnedKernel := by
  have e : pinnedKernel = fun z w : ℂ => kerH z w + 2 * P95.lm z + 2 * P95.lm w +
      -(2 * Real.log 4) := by
    funext z w; simp only [pinnedKernel, P95.lm]; ring
  rw [e]
  exact ker_add (ker_kerH hWin) (continuous_const.mul P95.continuous_lm) _

theorem gauss_fold : IsGauss hWin pinnedKernel S01.wholePlaneLaw
    fun h => restrictField hWin (fold h) := by
  have hh := free_plane
  obtain ⟨-, X, hX, hg⟩ := free_pin .plane P95.circ4_isPin hh
  have hg' : IsGauss ⊤ (pinKer kerC P95.circ4) S01.wholePlaneLaw
      fun h => shift h (-LQGMetric.circleAvg h 4 0) := by
    refine hg.congr ?_
    filter_upwards [P95.mean_eq measurable_id hh hX] with h a
    rw [a]; rfl
  have he := (hg'.even star_top le_rfl P95.ker_pin4 P95.pin4_star).restrict (V := hWin) le_top
  rw [← P95.pinnedKernel_eq] at he
  exact he

/-- Points of the slab of height at most `2^-N` lie in the layers from `N` on. -/
theorem low_subset (N : ℕ) {z : ℂ} (h1 : -1 / 2 ≤ z.re) (h2 : z.re ≤ 1 / 2) (h0 : 0 < z.im)
    (h5 : z.im ≤ (1 / 2 : ℝ) ^ N) : z ∈ boundaryLayer N := by
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near_of_lt_one h0
    (h5.trans (pow_le_one₀ (by norm_num) (by norm_num)))
    (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  have e : ∀ j : ℕ, (2 : ℝ) ^ (-(j : ℤ)) = (1 / 2) ^ j := fun j => by
    rw [zpow_neg, zpow_natCast, one_div, inv_pow]
  have hn3 : N ≤ n := by
    by_contra h
    have h6 : (1 / 2 : ℝ) ^ N ≤ (1 / 2) ^ (n + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith
  set M : ℝ := (2 : ℝ) ^ n with hM
  have hM0 : 0 < M := by positivity
  have hd : (1 / 2 : ℝ) ^ n = 1 / M := by rw [hM, one_div, one_div, inv_pow]
  set t := (z.re + 1 / 2) * M with ht
  have ht0 : 0 ≤ t := mul_nonneg (by linarith) hM0.le
  have ht1 : t ≤ M := by
    have : z.re + 1 / 2 ≤ 1 := by linarith
    calc t ≤ 1 * M := mul_le_mul_of_nonneg_right this hM0.le
      _ = M := one_mul M
  have hzt : z.re = -(1 / 2) + t * (1 / M) := by rw [ht]; field_simp; ring
  have key : ∃ i : ℕ, i < 2 ^ n ∧ (i : ℝ) ≤ t ∧ t ≤ i + 1 := by
    rcases ht1.eq_or_lt with h7 | h7
    · have h8 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      refine ⟨2 ^ n - 1, by omega, ?_, ?_⟩ <;> rw [Nat.cast_sub h8, h7, hM] <;> push_cast <;>
        linarith
    · refine ⟨⌊t⌋₊, ?_, Nat.floor_le ht0, (Nat.lt_floor_add_one t).le⟩
      rw [Nat.floor_lt ht0]; push_cast; exact h7
  obtain ⟨i, hi, hi1, hi2⟩ := key
  refine mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨hn3, mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨hi, ?_⟩⟩⟩⟩
  have hM' : 0 ≤ 1 / M := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e, hd, hzt]; linarith [mul_le_mul_of_nonneg_right hi1 hM']
  · rw [e, hd, hzt]; linarith [mul_le_mul_of_nonneg_right hi2 hM']
  · rw [e]; exact hn1.le
  · rw [e]; exact hn2

/-- The slab is the edge line, the low layers and one interior disk. -/
theorem slab_subset : slab (-1 / 2) (1 / 2) ⊆
    ({z | z.im = 0} ∪ boundaryLayer 3) ∪ Metric.closedBall ⟨0, 2⟩ (39 / 20) := by
  rintro z ⟨h1, h2, h3, h4⟩
  rcases h3.eq_or_lt with h0 | h0
  · exact Or.inl (Or.inl h0.symm)
  rcases le_or_gt z.im (1 / 8) with h5 | h5
  · exact Or.inl (Or.inr (low_subset 3 h1 h2 h0 (h5.trans (by norm_num))))
  · refine Or.inr ?_
    rw [Metric.mem_closedBall, dist_eq_norm]
    refine (abs_le_of_sq_le_sq' ?_ (by norm_num)).2
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, sub_zero]
    have := Real.pi_lt_d2
    nlinarith

/-- The half-plane area does not see the edge. -/
theorem edge_null (γ : ℝ) (h : PlaneField) : halfAreaBelow γ h {z | z.im = 0} = 0 := by
  have h1 : (S01.normalizedChaos γ (restrictField hWin h)) (points hWin)ᶜ = 0 := by
    simp only [S01.normalizedChaos, Measure.smul_apply, (P53.qArea_localMeasure γ _).1, smul_zero]
  have hsub : {z : ℂ | z.im = 0} ⊆ (points hWin)ᶜ := fun z hz hw => by
    have h2 : 0 < z.im := hw
    rw [show z.im = 0 from hz] at h2
    exact lt_irrefl _ h2
  exact measure_mono_null hsub h1

end CriticalFK.P97
