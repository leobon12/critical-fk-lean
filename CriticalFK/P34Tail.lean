import CriticalFK.P185WeakSpitzerReal
import CriticalFK.P185WeakSpitzerInt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Page 77: `P(S_n ≥ 0) → 1/2` and the Spitzer identity give the survival tail
`n^(-1/2+η)`. -/

noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal
namespace CriticalFK.P34

/-- The exponent in the generating function, at `z = 1 - 1/n`. -/
lemma exponent_bound (p : ℕ → ℝ) (hp0 : ∀ n, 0 ≤ p n) (hp1 : ∀ n, p n ≤ 1) {β : ℝ} (hβ : 0 ≤ β)
    (h : ∀ᶠ k in atTop, p k ≤ β) : ∃ B : ℝ, ∀ z : ℝ, 0 ≤ z → z < 1 →
      ∑' k : ℕ, z ^ (k + 1) / (k + 1) * p k ≤ B - β * Real.log (1 - z) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  refine ⟨N, fun z hz hz1 => ?_⟩
  have hs := Real.hasSum_pow_div_log_of_abs_lt_one (x := z) (by rwa [abs_of_nonneg hz])
  have hN' : ∀ k : ℕ, z ^ (k + 1) / ((k : ℝ) + 1) * p k ≤
      (if k < N then (1 : ℝ) else 0) + β * (z ^ (k + 1) / ((k : ℝ) + 1)) := by
    intro k
    have h0 : 0 ≤ z ^ (k + 1) / ((k : ℝ) + 1) := by positivity
    have h1 : z ^ (k + 1) / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have := pow_le_one₀ (n := k + 1) hz hz1.le
      linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    split_ifs with hk
    · have : z ^ (k + 1) / ((k : ℝ) + 1) * p k ≤ 1 :=
        mul_le_one₀ h1 (hp0 k) (hp1 k)
      have := mul_nonneg hβ h0
      linarith
    · rw [zero_add, mul_comm]
      exact mul_le_mul_of_nonneg_right (hN k (not_lt.1 hk)) h0
  have s1 : HasSum (fun k : ℕ => if k < N then (1 : ℝ) else 0) N := by
    have h1 := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ)
      (f := fun k : ℕ => if k < N then (1 : ℝ) else 0)
      (s := Finset.range N) (fun k hk => by simp at hk; simp [hk])
    have h2 : ∑ k ∈ Finset.range N, (if k < N then (1 : ℝ) else 0) = N := by
      rw [Finset.sum_ite_of_true (fun k hk => Finset.mem_range.1 hk)]; simp
    rwa [h2] at h1
  have s2 := s1.add (hs.mul_left β)
  have sm : Summable fun k : ℕ => z ^ (k + 1) / ((k : ℝ) + 1) * p k :=
    Summable.of_nonneg_of_le (fun k => mul_nonneg (by positivity) (hp0 k)) hN' s2.summable
  refine (Summable.tsum_le_tsum hN' sm s2.summable).trans (le_of_eq ?_)
  rw [s2.tsum_eq]; ring

/-- A decreasing sequence with generating function at most `exp(B)(1-z)^(-β)`. -/
lemma tail_of_series (q p : ℕ → ℝ) (hq0 : ∀ n, 0 ≤ q n) (hq1 : ∀ n, q n ≤ 1) (hq : Antitone q)
    (hp0 : ∀ n, 0 ≤ p n) (hp1 : ∀ n, p n ≤ 1)
    (H : ∀ z : ℝ, 0 ≤ z → z < 1 →
      ∑' n, z ^ n * q n = Real.exp (∑' k : ℕ, z ^ (k + 1) / (k + 1) * p k))
    (h : Tendsto p atTop (𝓝 (1 / 2))) (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → q n ≤ C * (n : ℝ) ^ (-(1 / 2 : ℝ) + η) := by
  obtain ⟨B, hB⟩ := exponent_bound p hp0 hp1 (β := 1 / 2 + η) (by positivity)
    ((h.eventually_lt_const (by linarith : (1 / 2 : ℝ) < 1 / 2 + η)).mono fun _ h => h.le)
  refine ⟨2 * (Real.exp B * 2 ^ (1 / 2 + η)), by positivity, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hx1 : 1 / (2 * (n : ℝ)) ≤ 1 / 2 := by
    apply one_div_le_one_div_of_le <;> linarith
  have hx0 : 0 < 1 / (2 * (n : ℝ)) := by positivity
  set z : ℝ := 1 - 1 / (2 * n) with hz
  have hz0 : 0 ≤ z := by linarith
  have hz1 : z < 1 := by linarith
  have hpow : ∀ k ≤ n, 1 / 2 ≤ z ^ k := by
    intro k hk
    have h1 := one_add_mul_le_pow (a := -(1 / (2 * (n : ℝ)))) (by linarith) n
    have h2 : 1 + (n : ℝ) * -(1 / (2 * (n : ℝ))) = 1 / 2 := by field_simp; norm_num
    rw [h2, ← sub_eq_add_neg, ← hz] at h1
    exact h1.trans (pow_le_pow_of_le_one hz0 hz1.le hk)
  have hs : Summable fun k => z ^ k * q k :=
    Summable.of_nonneg_of_le (fun k => mul_nonneg (by positivity) (hq0 k))
      (fun k => mul_le_of_le_one_right (by positivity) (hq1 k))
      (summable_geometric_of_lt_one hz0 hz1)
  have h1 : (n : ℝ) * (1 / 2 * q n) ≤ ∑' k, z ^ k * q k := by
    calc _ = ∑ _k ∈ Finset.range n, 1 / 2 * q n := by simp
      _ ≤ ∑ k ∈ Finset.range n, z ^ k * q k := Finset.sum_le_sum fun k hk => by
          have hk := (Finset.mem_range.1 hk).le
          exact mul_le_mul (hpow k hk) (hq hk) (hq0 n) (by positivity)
      _ ≤ _ := hs.sum_le_tsum _ fun k _ => mul_nonneg (by positivity) (hq0 k)
  have h2 : Real.exp (∑' k : ℕ, z ^ (k + 1) / (k + 1) * p k) ≤
      Real.exp B * (2 * (n : ℝ)) ^ (1 / 2 + η) := by
    rw [Real.rpow_def_of_pos (by positivity), ← Real.exp_add]
    refine Real.exp_le_exp.2 ((hB z hz0 hz1).trans (le_of_eq ?_))
    rw [hz, sub_sub_cancel, one_div (2 * (n : ℝ)), Real.log_inv]; ring
  rw [H z hz0 hz1] at h1
  have h3 := h1.trans h2
  rw [Real.mul_rpow (by norm_num) hn0.le] at h3
  have e : (n : ℝ) ^ (-(1 / 2 : ℝ) + η) * n = (n : ℝ) ^ (1 / 2 + η) := by
    rw [← Real.rpow_add_one hn0.ne']; congr 1; ring
  rw [← e] at h3
  refine le_of_mul_le_mul_right ?_ hn0
  linarith

open P185 in
theorem survival_tail (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hhalf : Tendsto (fun n : ℕ => ((Measure.pi (fun _ : Fin n => μ))
      {w | 0 ≤ ∑ i : Fin n, w i}).toReal) atTop (𝓝 (1 / 2))) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      ((Measure.pi (fun _ : Fin n => μ)) {w | ∀ k ≤ n,
        0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), w i}).toReal ≤
      C * (n : ℝ) ^ (-(1 / 2 : ℝ) + η) := by
  have b01 {n : ℕ} (s : Set (Fin n → ℝ)) :
      ((Measure.pi (fun _ : Fin n => μ)) s).toReal ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := Measure.pi fun _ => μ) (s := s))
    simpa using this
  refine tail_of_series _ (fun k => ((Measure.pi (fun _ : Fin (k + 1) => μ))
    {w | 0 ≤ ∑ i : Fin (k + 1), w i}).toReal) (fun _ => ENNReal.toReal_nonneg) (fun n => b01 _)
    (antitone_nat_of_succ_le fun n => ?_) (fun _ => ENNReal.toReal_nonneg) (fun n => b01 _)
    (WeakSpitzerReal_of μ) (hhalf.comp (tendsto_add_atTop_nat 1))
  have h1 := stay_mass μ n
  have h2 := stay_mass μ (n + 1)
  have h3 : (killed μ (Ici 0) (n + 1)).real univ ≤ (killed μ (Ici 0) n).real univ := by
    rw [killed]
    refine (ENNReal.toReal_mono (measure_ne_top _ _)
      (Measure.restrict_apply_le (μ := killed μ (Ici 0) n ∗ μ) _ _)).trans (le_of_eq ?_)
    rw [Measure.conv, Measure.map_apply (by fun_prop) .univ, preimage_univ,
      ← univ_prod_univ, Measure.prod_prod, measure_univ (μ := μ), mul_one, measureReal_def]
  rw [h1, h2] at h3
  exact h3

theorem spitzer_real : S09.WeakSpitzerReal := P185.WeakSpitzerReal_of
theorem spitzer_int : S09.WeakSpitzer := P185.WeakSpitzer_of

/-- The integer form of `survival_tail`. -/
theorem survival_tail_int (p : PMF ℤ)
    (hhalf : Tendsto (fun n : ℕ => ((F05.walkLaw p n).toMeasure {x | 0 ≤ x}).toReal)
      atTop (𝓝 (1 / 2))) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (F05.wordMeasure p n {w | ∀ k ≤ n, 0 ≤ F05.wordPrefix w k}).toReal ≤
        C * (n : ℝ) ^ (-(1 / 2 : ℝ) + η) := by
  have b01 {n : ℕ} (s : Set (Fin n → ℤ)) : (F05.wordMeasure p n s).toReal ≤ 1 := by
    have : IsProbabilityMeasure (F05.wordMeasure p n) := by
      unfold F05.wordMeasure; infer_instance
    have := ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := F05.wordMeasure p n) (s := s))
    simpa using this
  have b01' (k : ℕ) : ((F05.walkLaw p k).toMeasure {x | 0 ≤ x}).toReal ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top
      (prob_le_one (μ := (F05.walkLaw p k).toMeasure) (s := {x | 0 ≤ x}))
    simpa using this
  refine tail_of_series _ (fun k => ((F05.walkLaw p (k + 1)).toMeasure {x | 0 ≤ x}).toReal)
    (fun _ => ENNReal.toReal_nonneg) (fun n => b01 _)
    (antitone_nat_of_succ_le fun n => ?_) (fun _ => ENNReal.toReal_nonneg) (fun n => b01' _)
    (spitzer_int p) (hhalf.comp (tendsto_add_atTop_nat 1))
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => p.toMeasure) (Fin.last n)
  have h4 : F05.wordMeasure p n {w | ∀ k ≤ n, 0 ≤ F05.wordPrefix w k} =
      F05.wordMeasure p (n + 1) ((fun w => fun i : Fin n => w i.castSucc) ⁻¹'
        {w | ∀ k ≤ n, 0 ≤ F05.wordPrefix w k}) := by
    have h5 : MeasurePreserving (fun w : Fin (n + 1) → ℤ => fun i : Fin n => w i.castSucc)
        (F05.wordMeasure p (n + 1)) (F05.wordMeasure p n) := by
      unfold F05.wordMeasure
      have := measurePreserving_snd.comp hmp
      convert this using 1
      ext w i
      simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv, Fin.init]
    exact (h5.measure_preimage (MeasurableSet.of_discrete).nullMeasurableSet).symm
  have : IsProbabilityMeasure (F05.wordMeasure p (n + 1)) := by
    unfold F05.wordMeasure; infer_instance
  rw [h4]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun w hw k hk => ?_)
  have := hw k (by omega)
  convert this using 1
  unfold F05.wordPrefix
  rw [Fin.sum_univ_castSucc]
  simp [hk]

end CriticalFK.P34
