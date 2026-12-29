import CriticalFK.P97Whitney

/-! P283: the mass of the closed slab under the pinned field has all moments of order below 1/2, uniformly near 2.
The restricted moment of order `p` grows like `e^{(2p-1)y}` with the level `y` of the barrier, the barrier fails with
probability `e^{-y}`; Hölder gives `e^{(2q-1)y}` for the moment of order `q`. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.S03F1
open scoped ENNReal NNReal Classical
set_option autoImplicit false
namespace CriticalFK.P283
open S04 P97
open P95 (fold star_top)

theorem holder_set {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {F : Ω → ℝ≥0∞} (hF : Measurable F) (S : Set Ω)
    {p q : ℝ} (hq : 0 < q) (hqp : q < p) :
    ∫⁻ ω in S, F ω ^ q ∂P ≤ P S ^ (1 - q / p) * (∫⁻ ω in S, F ω ^ p ∂P) ^ (q / p) := by
  have hp : 0 < p := hq.trans hqp
  have h1 : q / p < 1 := (div_lt_one hp).2 hqp
  have h0 : 0 < q / p := div_pos hq hp
  have h : (p / q).HolderConjugate (1 / (1 - q / p)) := by
    rw [Real.holderConjugate_iff]
    refine ⟨(one_lt_div hq).2 hqp, ?_⟩
    rw [inv_div, one_div, inv_inv]; ring
  have := holder_split (P := P.restrict S) (D := fun _ => 1) measurable_const (A := F) hF.aemeasurable h q
  rw [show q * (p / q) = p by field_simp] at this
  simpa using this

/-- The restricted moment of the low layers with the exact growth in the level. -/
theorem layers_exact {p γ₀ : ℝ} (hp : p ∈ Ioo (1 / 2 : ℝ) 1) (H : LayerBound p γ₀) :
    ∃ (K : ℝ) (k : ℕ), 0 < K ∧ ∀ γ ∈ Ioo γ₀ 2, ∀ y : ℝ, 0 ≤ y →
      ∫⁻ h in barrier y, halfAreaBelow γ h (boundaryLayer 3) ^ p ∂pinnedLaw ≤
        ENNReal.ofReal (K * Real.exp ((2 * p - 1) * y) * (1 + y) ^ k) := by
  have hp0 : 0 < p := by linarith [hp.1]
  obtain ⟨C, hC, k, h⟩ := H
  obtain ⟨M, hM, hlog⟩ := log_poly k
  have hsum : Summable fun n : ℕ => (n : ℝ) ^ (-(5 / 4 : ℝ)) := Real.summable_nat_rpow.2 (by norm_num)
  have hs' : Summable fun n : ℕ => ((n + 3 : ℕ) : ℝ) ^ (-(5 / 4 : ℝ)) := (summable_nat_add_iff 3).2 hsum
  set T : ℝ := ∑' n : ℕ, ((n + 3 : ℕ) : ℝ) ^ (-(5 / 4 : ℝ)) with hT
  have hT0 : 0 ≤ T := tsum_nonneg fun n => by positivity
  refine ⟨C * M * (T + 1), k, by positivity, fun γ hγ y hy => ?_⟩
  have hmeas : ∀ n : ℕ, Measurable fun h => ∑ i ∈ Finset.range (2 ^ (n + 3)),
      halfAreaBelow γ h (whitneyCell (n + 3) i) ^ p := fun n =>
    Finset.measurable_fun_sum _ fun i _ =>
      ((Measure.measurable_coe (measurableSet_cell _ i)).comp (measurable_half γ)).pow_const p
  calc ∫⁻ h in barrier y, halfAreaBelow γ h (boundaryLayer 3) ^ p ∂pinnedLaw
      ≤ ∫⁻ h in barrier y, ∑' n : ℕ, ∑ i ∈ Finset.range (2 ^ (n + 3)),
          halfAreaBelow γ h (whitneyCell (n + 3) i) ^ p ∂pinnedLaw :=
        lintegral_mono fun h => layer_pow_le _ hp0 hp.2.le 3
    _ = ∑' n : ℕ, ∫⁻ h in barrier y, ∑ i ∈ Finset.range (2 ^ (n + 3)),
          halfAreaBelow γ h (whitneyCell (n + 3) i) ^ p ∂pinnedLaw :=
        lintegral_tsum fun n => (hmeas n).aemeasurable
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (C * M * Real.exp ((2 * p - 1) * y) * (1 + y) ^ k *
          ((n + 3 : ℕ) : ℝ) ^ (-(5 / 4 : ℝ))) := by
        refine ENNReal.tsum_le_tsum fun n => (h (n + 3) (by omega) γ hγ y hy).trans ?_
        refine ENNReal.ofReal_le_ofReal ?_
        have e1 : Real.exp ((γ * p - 1) * y) ≤ Real.exp ((2 * p - 1) * y) := by
          refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ hy)
          linarith [mul_le_mul_of_nonneg_right hγ.2.le hp0.le]
        have e2 := hlog (n + 3) (by omega) y hy
        have e3 : 0 ≤ (1 + y + Real.log (2 + ((n + 3 : ℕ) : ℝ))) ^ k * ((n + 3 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
          have : 0 ≤ Real.log (2 + ((n + 3 : ℕ) : ℝ)) :=
            Real.log_nonneg (by have : (0 : ℝ) ≤ ((n + 3 : ℕ) : ℝ) := Nat.cast_nonneg _
                                linarith)
          positivity
        calc _ = C * Real.exp ((γ * p - 1) * y) * ((1 + y + Real.log (2 + ((n + 3 : ℕ) : ℝ))) ^ k *
              ((n + 3 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) := by ring
          _ ≤ C * Real.exp ((2 * p - 1) * y) * (M * (1 + y) ^ k * ((n + 3 : ℕ) : ℝ) ^ (-(5 / 4 : ℝ))) := by gcongr
          _ = _ := by ring
    _ ≤ _ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (hs'.mul_left _), tsum_mul_left, ← hT]
        refine ENNReal.ofReal_le_ofReal ?_
        calc _ ≤ C * M * Real.exp ((2 * p - 1) * y) * (1 + y) ^ k * (T + 1) := by gcongr; linarith
          _ = _ := by ring

theorem low_moment_q (hL : L4_3_barrier) {p γ₀ q : ℝ} (hp : p ∈ Ioo (1 / 2 : ℝ) 1) (hq : 0 < q) (hq2 : q < 1 / 2)
    (H : LayerBound p γ₀) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ γ ∈ Ioo γ₀ 2, ∫⁻ h, halfAreaBelow γ h (boundaryLayer 3) ^ q ∂pinnedLaw ≤ C := by
  have hp0 : 0 < p := by linarith [hp.1]
  have hqp : q < p := by linarith [hp.1]
  have r0 : 0 < q / p := div_pos hq hp0
  have r1 : q / p < 1 := (div_lt_one hp0).2 hqp
  obtain ⟨C, hC, m, hb⟩ := hL
  obtain ⟨K, k, hK, hE⟩ := layers_exact hp H
  set A : ℝ := K + 1 with hA
  have hA0 : 1 ≤ A := by linarith
  set B : ℝ := Real.exp 1 * (C + 1) with hB
  have hB1 : 1 ≤ B := by
    have := Real.one_le_exp (zero_le_one' ℝ); rw [hB]; nlinarith
  set n := m + k
  let a : ℕ → ℝ := fun j => A * B * ((1 + (j : ℝ)) ^ n * Real.exp (-(1 - 2 * q) * j))
  have ha : ∀ j, 0 ≤ a j := fun j => by positivity
  refine ⟨∑' j : ℕ, ENNReal.ofReal (a j), ?_, fun γ hγ => ?_⟩
  · rw [← ENNReal.ofReal_tsum_of_nonneg ha ((summable_bands n (by linarith)).mul_left _)]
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
  have hj : ∀ j : ℕ, ∫⁻ h in R j, halfAreaBelow γ h (boundaryLayer 3) ^ q ∂pinnedLaw ≤ ENNReal.ofReal (a j) := by
    intro j
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have h1 : (1 : ℝ) ≤ 1 + (j : ℝ) := by linarith
    have hE' : ∫⁻ h in R j, halfAreaBelow γ h (boundaryLayer 3) ^ p ∂pinnedLaw ≤
        ENNReal.ofReal (A * (1 + (j : ℝ)) ^ k * Real.exp ((2 * p - 1) * j)) := by
      refine (lintegral_mono_set sdiff_subset).trans ((hE γ hγ j hj0).trans (ENNReal.ofReal_le_ofReal ?_))
      calc _ = K * (1 + (j : ℝ)) ^ k * Real.exp ((2 * p - 1) * j) := by ring
        _ ≤ _ := by gcongr; linarith
    refine (holder_set hF (R j) hq hqp).trans ((mul_le_mul'
      (ENNReal.rpow_le_rpow (hR j) (by linarith)) (ENNReal.rpow_le_rpow hE' r0.le)).trans ?_)
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by linarith),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) r0.le, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have b1 : (1 : ℝ) ≤ B * (1 + (j : ℝ)) ^ m := one_le_mul_of_one_le_of_one_le hB1 (one_le_pow₀ h1)
    have b2 : (1 : ℝ) ≤ A * (1 + (j : ℝ)) ^ k := one_le_mul_of_one_le_of_one_le hA0 (one_le_pow₀ h1)
    rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le,
      Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul, ← Real.exp_mul]
    have c1 := Real.rpow_le_rpow_of_exponent_le b1 (show 1 - q / p ≤ 1 by linarith)
    have c2 := Real.rpow_le_rpow_of_exponent_le b2 r1.le
    rw [Real.rpow_one] at c1 c2
    calc _ = ((B * (1 + (j : ℝ)) ^ m) ^ (1 - q / p) * (A * (1 + (j : ℝ)) ^ k) ^ (q / p)) *
          (Real.exp (-(j : ℝ) * (1 - q / p)) * Real.exp ((2 * p - 1) * j * (q / p))) := by ring
      _ ≤ ((B * (1 + (j : ℝ)) ^ m) * (A * (1 + (j : ℝ)) ^ k)) *
          (Real.exp (-(j : ℝ) * (1 - q / p)) * Real.exp ((2 * p - 1) * j * (q / p))) := by gcongr
      _ = a j := by
          rw [← Real.exp_add, show -(j : ℝ) * (1 - q / p) + (2 * p - 1) * j * (q / p) = -(1 - 2 * q) * j by
            field_simp; ring]
          simp only [a, n, pow_add]; ring
  calc ∫⁻ h, halfAreaBelow γ h (boundaryLayer 3) ^ q ∂pinnedLaw
      = ∫⁻ h in ⋃ j, R j, halfAreaBelow γ h (boundaryLayer 3) ^ q ∂pinnedLaw := by
        rw [Measure.restrict_eq_self_of_ae_mem hcov]
    _ ≤ ∑' j, ∫⁻ h in R j, halfAreaBelow γ h (boundaryLayer 3) ^ q ∂pinnedLaw := lintegral_iUnion_le _ _
    _ ≤ _ := ENNReal.tsum_le_tsum hj

/-- **All moments of order below 1/2 of the slab**, uniformly near the critical value. -/
theorem slab_moment_q {q : ℝ} (hq : 0 < q) (hq2 : q < 1 / 2) : ∃ γ₀ : ℝ, Subcritical γ₀ ∧ ∃ C : ℝ≥0∞, C < ⊤ ∧
    ∀ γ ∈ Ioo γ₀ 2, ∫⁻ h, halfAreaBelow γ h (slab (-1 / 2) (1 / 2)) ^ q ∂pinnedLaw ≤ C := by
  have h1 := P94.L4_2_subcritical_of
  have h2 := P96.L4_3_barrier_of
  obtain ⟨p₀, γ₁, hp₀, hγ₁, Hloc⟩ := loc_moment h1
  obtain ⟨p₁, γ₂, hp₁, hγ₂, Hball⟩ := ball_moment h1 (z := ⟨0, 2⟩) (r := 39 / 20) (R := 2)
    (by norm_num) (by norm_num) highDisk_le
  set p := (1 / 2 + p₀) / 2 with hpd
  have hp12 : 1 / 2 < p := by rw [hpd]; linarith [hp₀.1]
  have hpp : p < p₀ := by rw [hpd]; linarith [hp₀.1]
  have hp1 : p < 1 := hpp.trans hp₀.2
  have hp0 : 0 < p := by linarith
  set γ₀ := max (max γ₁ γ₂) ((1 / p + 2) / 2) with hγd
  have hinv : 1 / p < 2 := by rw [div_lt_iff₀ hp0]; linarith
  have g1 : γ₁ ≤ γ₀ := (le_max_left _ _).trans (le_max_left _ _)
  have g2 : γ₂ ≤ γ₀ := (le_max_right _ _).trans (le_max_left _ _)
  have g3 : (1 / p + 2) / 2 ≤ γ₀ := le_max_right _ _
  have hlt : γ₀ < 2 := max_lt (max_lt hγ₁.2 hγ₂.2) (by linarith)
  have hγ0 : 0 < γ₀ := ((Real.sqrt_nonneg _).trans_lt hγ₁.1).trans_le g1
  have hgp : 1 < γ₀ * p := by
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right g3 hp0.le)
    have : (1 / p + 2) / 2 * p = (1 + 2 * p) / 2 := by field_simp
    rw [this]; linarith
  obtain ⟨D, hD, hloc⟩ := Hloc p ⟨hp0, hpp⟩
  obtain ⟨D', hD', hball⟩ := Hball ker_pinned measurable_rfold gauss_fold free_fold q ⟨hq, by linarith [hp₁.1]⟩
  have HL := layer_bound P95.U4_2_ballot_of hp0 hγ0 hgp hD fun γ hγ => hloc γ ⟨g1.trans_lt hγ.1, hγ.2⟩
  obtain ⟨C, hC, h⟩ := low_moment_q h2 ⟨hp12, hp1⟩ hq hq2 HL
  refine ⟨γ₀, ⟨hγ₁.1.trans_le g1, hlt⟩, C + D', ENNReal.add_lt_top.2 ⟨hC, hD'⟩, fun γ hγ => ?_⟩
  have m1 : Measurable fun h => halfAreaBelow γ h (boundaryLayer 3) ^ q :=
    ((Measure.measurable_coe (measurableSet_layer 3)).comp (measurable_half γ)).pow_const _
  have m2 : Measurable fun h => halfAreaBelow γ h (Metric.closedBall ⟨0, 2⟩ (39 / 20)) ^ q :=
    ((Measure.measurable_coe measurableSet_closedBall).comp (measurable_half γ)).pow_const _
  calc ∫⁻ h, halfAreaBelow γ h (slab (-1 / 2) (1 / 2)) ^ q ∂pinnedLaw
      ≤ ∫⁻ h, (halfAreaBelow γ h (boundaryLayer 3) ^ q +
          halfAreaBelow γ h (Metric.closedBall ⟨0, 2⟩ (39 / 20)) ^ q) ∂pinnedLaw := by
        refine lintegral_mono fun h => ?_
        refine (ENNReal.rpow_le_rpow ?_ hq.le).trans (ENNReal.rpow_add_le_add_rpow _ _ hq.le (by linarith))
        have e1 : halfAreaBelow γ h ({z | z.im = 0} ∪ boundaryLayer 3) ≤ halfAreaBelow γ h (boundaryLayer 3) :=
          (measure_union_le _ _).trans (by rw [edge_null, zero_add])
        exact (measure_mono slab_subset).trans ((measure_union_le _ _).trans (add_le_add e1 le_rfl))
    _ = _ := lintegral_add_left m1 _
    _ ≤ C + D' := by
        refine add_le_add (h γ hγ) ?_
        rw [P95.pinnedLaw_eq, lintegral_map m2 P95.measurable_fold]
        exact hball γ ⟨g2.trans_lt hγ.1, hγ.2⟩

end CriticalFK.P283
