import CriticalFK.P97Layer
import MoT.S03A5B

/-!
# P97: summation of the dyadic layers (clause 2 of U4.2-whitney)
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P97
open S04

theorem finset_rpow_le {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞) {p : ℝ} (hp : 0 < p)
    (hp1 : p ≤ 1) : (∑ i ∈ s, f i) ^ p ≤ ∑ i ∈ s, f i ^ p := by
  induction s using Finset.induction_on with
  | empty => simp [ENNReal.zero_rpow_of_pos hp]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (ENNReal.rpow_add_le_add_rpow _ _ hp.le hp1).trans (add_le_add le_rfl ih)

/-- The logarithms cost less than a quarter power. -/
theorem log_poly (k : ℕ) : ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ, 1 ≤ n → ∀ y : ℝ, 0 ≤ y →
    (1 + y + Real.log (2 + (n : ℝ))) ^ k * (n : ℝ) ^ (-(3 / 2 : ℝ)) ≤
      M * (1 + y) ^ k * (n : ℝ) ^ (-(5 / 4 : ℝ)) := by
  set η : ℝ := 1 / (4 * (k + 1)) with hη
  have hη0 : 0 < η := by positivity
  set A : ℝ := 1 + 3 ^ η / η with hA
  have hA0 : 0 < A := by positivity
  refine ⟨A ^ k, by positivity, fun n hn y hy => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have h1 : Real.log (2 + (n : ℝ)) ≤ 3 ^ η / η * (n : ℝ) ^ η := by
    refine (Real.log_le_rpow_div (by positivity) hη0).trans ?_
    rw [div_mul_eq_mul_div, ← Real.mul_rpow (by norm_num) hn0.le]
    gcongr
    linarith
  have h2 : (1 : ℝ) ≤ (n : ℝ) ^ η := Real.one_le_rpow hn1 hη0.le
  have hl : 0 ≤ Real.log (2 + (n : ℝ)) := Real.log_nonneg (by linarith)
  have h3 : 1 + y + Real.log (2 + (n : ℝ)) ≤ A * (1 + y) * (n : ℝ) ^ η := by
    calc 1 + y + Real.log (2 + (n : ℝ)) ≤ (1 + y) * (1 + Real.log (2 + (n : ℝ))) := by
          nlinarith [mul_nonneg hy hl]
      _ ≤ (1 + y) * ((n : ℝ) ^ η + 3 ^ η / η * (n : ℝ) ^ η) := by gcongr
      _ = _ := by rw [hA]; ring
  have h4 : ((n : ℝ) ^ η) ^ k ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
    refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
    rw [hη, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  calc (1 + y + Real.log (2 + (n : ℝ))) ^ k * (n : ℝ) ^ (-(3 / 2 : ℝ))
      ≤ (A * (1 + y) * (n : ℝ) ^ η) ^ k * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
        gcongr
    _ = A ^ k * (1 + y) ^ k * (((n : ℝ) ^ η) ^ k * (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
        rw [mul_pow, mul_pow]; ring
    _ ≤ A ^ k * (1 + y) ^ k * ((n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (-(3 / 2 : ℝ))) := by gcongr
    _ = _ := by rw [← Real.rpow_add hn0]; norm_num

theorem measurableSet_layer (N : ℕ) : MeasurableSet (boundaryLayer N) :=
  MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun i =>
    MeasurableSet.iUnion fun _ => measurableSet_cell n i

/-- The mass of all layers below height `2^-N`, to the power `p`. -/
theorem layer_pow_le (μ : Measure ℂ) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (N : ℕ) :
    μ (boundaryLayer N) ^ p ≤
      ∑' n : ℕ, ∑ i ∈ Finset.range (2 ^ (n + N)), μ (whitneyCell (n + N) i) ^ p := by
  have h1 : boundaryLayer N ⊆ ⋃ n : ℕ, ⋃ i ∈ Finset.range (2 ^ (n + N)),
      whitneyCell (n + N) i := by
    intro z hz
    simp only [boundaryLayer, mem_iUnion] at hz
    obtain ⟨n, hn, i, hi, h⟩ := hz
    simp only [mem_iUnion]
    refine ⟨n - N, i, ?_, ?_⟩
    · rw [Nat.sub_add_cancel hn]; exact Finset.mem_range.2 hi
    · rw [Nat.sub_add_cancel hn]; exact h
  calc μ (boundaryLayer N) ^ p
      ≤ (∑' n : ℕ, ∑ i ∈ Finset.range (2 ^ (n + N)), μ (whitneyCell (n + N) i)) ^ p := by
        refine ENNReal.rpow_le_rpow ((measure_mono h1).trans ((measure_iUnion_le _).trans ?_)) hp.le
        exact ENNReal.tsum_le_tsum fun n => measure_biUnion_finset_le _ _
    _ ≤ ∑' n : ℕ, (∑ i ∈ Finset.range (2 ^ (n + N)), μ (whitneyCell (n + N) i)) ^ p :=
        MoT.S03A5.tsum_rpow_le hp hp1 _
    _ ≤ _ := ENNReal.tsum_le_tsum fun n => finset_rpow_le _ _ hp hp1

/-- **The restricted moment of the whole boundary layer**, with an explicit tail. -/
theorem layers_bound {p γ₀ : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hγ₀ : 0 < γ₀) (H : LayerBound p γ₀) :
    ∃ (K : ℝ) (k : ℕ) (T : ℕ → ℝ), 0 < K ∧ (∀ N, 0 ≤ T N) ∧ Tendsto T atTop (𝓝 0) ∧
      ∀ N : ℕ, 3 ≤ N → ∀ γ ∈ Ioo γ₀ 2, ∀ y : ℝ, 0 ≤ y →
        ∫⁻ h in barrier y, halfAreaBelow γ h (boundaryLayer N) ^ p ∂pinnedLaw ≤
          ENNReal.ofReal (K * Real.exp y * (1 + y) ^ k * T N) := by
  obtain ⟨C, hC, k, h⟩ := H
  obtain ⟨M, hM, hlog⟩ := log_poly k
  have hsum : Summable fun n : ℕ => (n : ℝ) ^ (-(5 / 4 : ℝ)) :=
    Real.summable_nat_rpow.2 (by norm_num)
  refine ⟨C * M, k, fun N => ∑' n : ℕ, ((n + N : ℕ) : ℝ) ^ (-(5 / 4 : ℝ)), by positivity,
    fun N => tsum_nonneg fun n => by positivity, tendsto_sum_nat_add fun n : ℕ => (n : ℝ) ^ (-(5 / 4 : ℝ)), fun N hN γ hγ y hy => ?_⟩
  have hs' : Summable fun n : ℕ => ((n + N : ℕ) : ℝ) ^ (-(5 / 4 : ℝ)) :=
    (summable_nat_add_iff N).2 hsum
  have hmeas : ∀ n : ℕ, Measurable fun h => ∑ i ∈ Finset.range (2 ^ (n + N)),
      halfAreaBelow γ h (whitneyCell (n + N) i) ^ p := fun n =>
    Finset.measurable_fun_sum _ fun i _ =>
      ((Measure.measurable_coe (measurableSet_cell _ i)).comp (measurable_half γ)).pow_const p
  calc ∫⁻ h in barrier y, halfAreaBelow γ h (boundaryLayer N) ^ p ∂pinnedLaw
      ≤ ∫⁻ h in barrier y, ∑' n : ℕ, ∑ i ∈ Finset.range (2 ^ (n + N)),
          halfAreaBelow γ h (whitneyCell (n + N) i) ^ p ∂pinnedLaw :=
        lintegral_mono fun h => layer_pow_le _ hp.1 hp.2.le N
    _ = ∑' n : ℕ, ∫⁻ h in barrier y, ∑ i ∈ Finset.range (2 ^ (n + N)),
          halfAreaBelow γ h (whitneyCell (n + N) i) ^ p ∂pinnedLaw :=
        lintegral_tsum fun n => (hmeas n).aemeasurable
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (C * M * Real.exp y * (1 + y) ^ k *
          ((n + N : ℕ) : ℝ) ^ (-(5 / 4 : ℝ))) := by
        refine ENNReal.tsum_le_tsum fun n => (h (n + N) (by omega) γ hγ y hy).trans ?_
        refine ENNReal.ofReal_le_ofReal ?_
        have e1 : Real.exp ((γ * p - 1) * y) ≤ Real.exp y := by
          refine Real.exp_le_exp.2 ?_
          have h1 : γ * p ≤ 2 := by nlinarith [hγ.1, hγ.2, hp.1, hp.2]
          nlinarith
        have e2 := hlog (n + N) (by omega) y hy
        have e3 : 0 ≤ (1 + y + Real.log (2 + ((n + N : ℕ) : ℝ))) ^ k *
            ((n + N : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
          have : 0 ≤ Real.log (2 + ((n + N : ℕ) : ℝ)) :=
            Real.log_nonneg (by have : (0 : ℝ) ≤ ((n + N : ℕ) : ℝ) := Nat.cast_nonneg _
                                linarith)
          positivity
        calc _ = C * Real.exp ((γ * p - 1) * y) * ((1 + y + Real.log (2 + ((n + N : ℕ) : ℝ))) ^ k *
              ((n + N : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) := by ring
          _ ≤ C * Real.exp y * (M * (1 + y) ^ k * ((n + N : ℕ) : ℝ) ^ (-(5 / 4 : ℝ))) := by gcongr
          _ = _ := by ring
    _ = _ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (hs'.mul_left _), tsum_mul_left]

instance : IsProbabilityMeasure pinnedLaw := by
  have := P40.wholePlaneLaw_normalized.1.gaussian.isProbabilityMeasure
  rw [P95.pinnedLaw_eq]
  infer_instance

theorem exp_poly_tendsto (k : ℕ) (C : ℝ) :
    Tendsto (fun y : ℕ => C * (1 + (y : ℝ)) ^ k * Real.exp (-(y : ℝ))) atTop (𝓝 0) := by
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
    (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
  have h2 := h1.const_mul (C * Real.exp 1)
  rw [mul_zero] at h2
  refine h2.congr fun y => ?_
  simp only [Function.comp]
  rw [show -(1 + (y : ℝ)) = -1 + -(y : ℝ) by ring, Real.exp_add, Real.exp_neg 1]
  field_simp

/-- Clause 2: **no mass concentrates at the free edge**, uniformly in the coupling. -/
theorem clause_two (hL : L4_3_barrier) {p γ₀ : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hγ₀ : 0 < γ₀)
    (H : LayerBound p γ₀) :
    ∀ ε δ : ℝ, 0 < ε → 0 < δ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ γ ∈ Ioo γ₀ 2,
      pinnedLaw {h | ENNReal.ofReal ε < halfAreaBelow γ h (boundaryLayer n)} ≤
        ENNReal.ofReal δ := by
  intro ε δ hε hδ
  obtain ⟨C, hC, m, hb⟩ := hL
  obtain ⟨K, k, T, hK, hT0, hT, hE⟩ := layers_bound hp hγ₀ H
  obtain ⟨y, hy⟩ := ((exp_poly_tendsto m C).eventually_le_const (half_pos hδ)).exists
  have hy0 : (0 : ℝ) ≤ y := Nat.cast_nonneg y
  have hεp : 0 < ε ^ p := Real.rpow_pos_of_pos hε p
  have h1 : Tendsto (fun N => K * Real.exp y * (1 + (y : ℝ)) ^ k * T N) atTop (𝓝 0) := by
    simpa using hT.const_mul (K * Real.exp y * (1 + (y : ℝ)) ^ k)
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (h1.eventually_le_const (show 0 < ε ^ p * (δ / 2) by positivity))
  refine ⟨max N 3, fun n hn γ hγ => ?_⟩
  set F : PlaneField → ℝ≥0∞ := fun h => halfAreaBelow γ h (boundaryLayer n) ^ p
  have hF : Measurable F :=
    ((Measure.measurable_coe (measurableSet_layer n)).comp (measurable_half γ)).pow_const p
  have h2 : ENNReal.ofReal (ε ^ p) * (pinnedLaw.restrict (barrier y)) {h | ENNReal.ofReal (ε ^ p) ≤
      F h} ≤ ENNReal.ofReal (ε ^ p) * ENNReal.ofReal (δ / 2) := by
    refine (mul_meas_ge_le_lintegral hF _).trans ((hE n (le_of_max_le_right hn) γ hγ y hy0).trans ?_)
    rw [← ENNReal.ofReal_mul hεp.le]
    exact ENNReal.ofReal_le_ofReal (hN n (le_of_max_le_left hn))
  have h3 := (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hεp).ne'
    ENNReal.ofReal_ne_top).1 h2
  have h4 : {h | ENNReal.ofReal ε < halfAreaBelow γ h (boundaryLayer n)} ⊆
      ({h | ENNReal.ofReal (ε ^ p) ≤ F h} ∩ barrier y) ∪ (barrier y)ᶜ := by
    intro h hh
    by_cases hbh : h ∈ barrier y
    · refine Or.inl ⟨?_, hbh⟩
      show ENNReal.ofReal (ε ^ p) ≤ _
      rw [← ENNReal.ofReal_rpow_of_pos hε]
      exact ENNReal.rpow_le_rpow (le_of_lt hh) hp.1.le
    · exact Or.inr hbh
  refine (measure_mono h4).trans ((measure_union_le _ _).trans ?_)
  rw [← Measure.restrict_apply (measurableSet_le measurable_const hF),
    show δ = δ / 2 + δ / 2 by ring, ENNReal.ofReal_add (half_pos hδ).le (half_pos hδ).le]
  exact add_le_add h3 ((hb y hy0).2.trans (ENNReal.ofReal_le_ofReal hy))

end CriticalFK.P97
