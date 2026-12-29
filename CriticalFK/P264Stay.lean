import CriticalFK.P264Three
import CriticalFK.P34Tail

/-! The product of the survival probabilities of the walk and of the reflected walk is `O(1/n)`:
the two Spitzer exponents add up to `log 1/(1-z)`, up to the ties at zero. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace CriticalFK.P264

lemma refl_word (p : PMF ℤ) (n : ℕ) :
    (F05.wordMeasure p n).map (fun w i => -w i) = F05.wordMeasure (refl p) n := by
  have h1 := Measure.pi_map_pi (μ := fun _ : Fin n => p.toMeasure)
    (f := fun _ (x : ℤ) => -x) (hμ := fun _ => by
      have := Measure.isProbabilityMeasure_map_iff (μ := p.toMeasure)
        (measurable_of_countable (fun x : ℤ => -x)).aemeasurable |>.2 inferInstance
      infer_instance) fun _ => (measurable_of_countable _).aemeasurable
  have h2 : (refl p).toMeasure = p.toMeasure.map (fun x => -x) :=
    (PMF.toMeasure_map (fun x : ℤ => -x) p (measurable_of_countable _)).symm
  unfold F05.wordMeasure
  rw [h2, ← h1]

lemma walk_word (p : PMF ℤ) (n : ℕ) (A : Set ℤ) :
    (F05.walkLaw p n).toMeasure A = F05.wordMeasure p n {w | ∑ i, w i ∈ A} := by
  have hs : P185.stay univ n = univ := by ext w; simp [P185.stay]
  have h := P185.walkLaw_real p n
  rw [P185.killed_eq_map _ .univ (mem_univ _), hs, Measure.restrict_univ, P185.pi_realLaw,
    Measure.map_map (P185.measurable_psum _ _) (measurable_of_countable _)] at h
  have hA : MeasurableSet ((fun x : ℤ => (x : ℝ)) '' A) := (A.to_countable.image _).measurableSet
  have h1 := congrArg (fun ν => ν ((fun x : ℤ => (x : ℝ)) '' A)) h
  rw [Measure.map_apply P185.measurable_castZ hA, Measure.map_apply (measurable_of_countable _) hA,
    preimage_image_eq _ Int.cast_injective] at h1
  rw [h1]
  congr 1
  ext w
  simp only [mem_preimage, Function.comp, P185.psum_full, mem_ofPred_eq]
  rw [← Int.cast_sum]
  exact Int.cast_injective.mem_set_image

lemma series_ge (q : ℕ → ℝ) (hq0 : ∀ n, 0 ≤ q n) (hq1 : ∀ n, q n ≤ 1) (hq : Antitone q)
    {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * (1 / 2 * q n) ≤ ∑' k, (1 - 1 / (2 * (n : ℝ))) ^ k * q k := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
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
  calc _ = ∑ _k ∈ Finset.range n, 1 / 2 * q n := by simp
    _ ≤ ∑ k ∈ Finset.range n, z ^ k * q k := Finset.sum_le_sum fun k hk => by
        have hk := (Finset.mem_range.1 hk).le
        exact mul_le_mul (hpow k hk) (hq hk) (hq0 n) (by positivity)
    _ ≤ _ := hs.sum_le_tsum _ fun k _ => mul_nonneg (by positivity) (hq0 k)

instance (p : PMF ℤ) (n : ℕ) : IsProbabilityMeasure (F05.wordMeasure p n) := by
  unfold F05.wordMeasure; infer_instance

lemma toReal_le_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (s : Set Ω) : (μ s).toReal ≤ 1 := by
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := μ) (s := s))

lemma stay_antitone (p : PMF ℤ) :
    Antitone fun n => (F05.wordMeasure p n (stay n)).toReal := by
  refine antitone_nat_of_succ_le fun n => ENNReal.toReal_mono (measure_ne_top _ _) ?_
  have e (n : ℕ) : F05.wordMeasure p n (stay n) =
      seqLaw p.toMeasure {w | ∀ k ≤ n, 0 ≤ ∑ i ∈ Finset.range k, w i} := by
    unfold F05.wordMeasure
    rw [← word_marginal, Measure.map_apply (measurable_word _) MeasurableSet.of_discrete]
    congr 1; ext w
    exact forall₂_congr fun k hk => by rw [prefix_seq _ hk]
  rw [e, e]
  exact measure_mono fun w hw k hk => hw k (by omega)

theorem stay_product (p : PMF ℤ) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hz : ∀ k : ℕ, (F05.wordMeasure p (k + 1) {w | ∑ i, w i = 0}).toReal ≤ C₀ / (k + 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (F05.wordMeasure p n (stay n)).toReal *
      (F05.wordMeasure (refl p) n (stay n)).toReal ≤ C / n := by
  let a (p : PMF ℤ) (k : ℕ) : ℝ := ((F05.walkLaw p (k + 1)).toMeasure {x | 0 ≤ x}).toReal
  have ha0 (p : PMF ℤ) (k : ℕ) : 0 ≤ a p k := ENNReal.toReal_nonneg
  have ha1 (p : PMF ℤ) (k : ℕ) : a p k ≤ 1 := toReal_le_one _ _
  have hab (k : ℕ) : a p k + a (refl p) k ≤ 1 + C₀ / (k + 1) := by
    have e1 : a p k = (F05.wordMeasure p (k + 1)).real {w | 0 ≤ ∑ i, w i} := by
      simp only [a]; rw [walk_word]; rfl
    have e2 : a (refl p) k = (F05.wordMeasure p (k + 1)).real {w | ∑ i, w i ≤ 0} := by
      simp only [a]
      rw [walk_word, ← refl_word, Measure.map_apply (measurable_of_countable _)
        MeasurableSet.of_discrete]
      rw [measureReal_def]; congr 2; ext w
      simp
    have h1 := measureReal_union_add_inter (μ := F05.wordMeasure p (k + 1))
      (s := {w | 0 ≤ ∑ i, w i}) (t := {w | ∑ i, w i ≤ 0}) MeasurableSet.of_discrete
    have h2 : (F05.wordMeasure p (k + 1)).real ({w | 0 ≤ ∑ i, w i} ∪ {w | ∑ i, w i ≤ 0}) ≤ 1 :=
      toReal_le_one _ _
    have h3 : ({w | 0 ≤ ∑ i, w i} ∩ {w | ∑ i, w i ≤ 0} : Set (Fin (k + 1) → ℤ)) =
        {w | ∑ i, w i = 0} := by
      ext w; simp only [mem_inter_iff, mem_ofPred_eq]; omega
    rw [h3] at h1
    have h4 := hz k
    rw [← measureReal_def] at h4
    rw [e1, e2, ← h1]; linarith
  have hsq : Summable fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2 := by
    have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2))
    simpa using this
  set B : ℝ := C₀ * ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 2 with hB
  refine ⟨8 * Real.exp B, by positivity, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have q1 := series_ge _ (fun _ => ENNReal.toReal_nonneg) (fun n => toReal_le_one _ _)
    (stay_antitone p) hn
  have q2 := series_ge _ (fun _ => ENNReal.toReal_nonneg) (fun n => toReal_le_one _ _)
    (stay_antitone (refl p)) hn
  have hx1 : 1 / (2 * (n : ℝ)) ≤ 1 / 2 := by
    apply one_div_le_one_div_of_le <;> linarith
  have hx0 : 0 < 1 / (2 * (n : ℝ)) := by positivity
  have hlog : -Real.log (1 - (1 - 1 / (2 * (n : ℝ)))) = Real.log (2 * n) := by
    rw [sub_sub_cancel, one_div, Real.log_inv, neg_neg]
  set z : ℝ := 1 - 1 / (2 * n) with hzdef
  have hz0 : 0 ≤ z := by linarith
  have hz1 : z < 1 := by linarith
  have sp1 := P34.spitzer_int p z hz0 hz1
  have sp2 := P34.spitzer_int (refl p) z hz0 hz1
  have hs := Real.hasSum_pow_div_log_of_abs_lt_one (x := z) (by rwa [abs_of_nonneg hz0])
  have hle1 (k : ℕ) : z ^ (k + 1) / ((k : ℝ) + 1) ≤ 1 / (k + 1) := by
    gcongr; exact pow_le_one₀ hz0 hz1.le
  have hsa (p : PMF ℤ) : Summable fun k : ℕ => z ^ (k + 1) / ((k : ℝ) + 1) * a p k :=
    Summable.of_nonneg_of_le (fun k => mul_nonneg (by positivity) (ha0 p k))
      (fun k => mul_le_of_le_one_right (by positivity) (ha1 p k)) hs.summable
  have hexp : ∑' k : ℕ, z ^ (k + 1) / ((k : ℝ) + 1) * a p k +
      ∑' k : ℕ, z ^ (k + 1) / ((k : ℝ) + 1) * a (refl p) k ≤ Real.log (2 * n) + B := by
    rw [← (hsa p).tsum_add (hsa _), ← hlog, ← hs.tsum_eq, hB, ← tsum_mul_left,
      ← hs.summable.tsum_add (hsq.mul_left _)]
    refine ((hsa p).add (hsa _)).tsum_le_tsum (fun k => ?_) (hs.summable.add (hsq.mul_left _))
    have h0 : 0 ≤ z ^ (k + 1) / ((k : ℝ) + 1) := by positivity
    calc _ = z ^ (k + 1) / ((k : ℝ) + 1) * (a p k + a (refl p) k) := by ring
      _ ≤ z ^ (k + 1) / ((k : ℝ) + 1) * (1 + C₀ / (k + 1)) :=
          mul_le_mul_of_nonneg_left (hab k) h0
      _ = z ^ (k + 1) / ((k : ℝ) + 1) + z ^ (k + 1) / ((k : ℝ) + 1) * (C₀ / (k + 1)) := by ring
      _ ≤ z ^ (k + 1) / ((k : ℝ) + 1) + 1 / ((k : ℝ) + 1) * (C₀ / (k + 1)) := by
          gcongr; exact pow_le_one₀ hz0 hz1.le
      _ = _ := by field_simp
  have hprod := mul_le_mul q1 q2 (by positivity) (le_trans (by positivity) q1)
  have e3 : (∑' k, z ^ k * (F05.wordMeasure p k (stay k)).toReal) *
      (∑' k, z ^ k * (F05.wordMeasure (refl p) k (stay k)).toReal) ≤ 2 * n * Real.exp B := by
    calc _ = Real.exp (∑' k : ℕ, z ^ (k + 1) / ((k : ℝ) + 1) * a p k +
          ∑' k : ℕ, z ^ (k + 1) / ((k : ℝ) + 1) * a (refl p) k) := by
            rw [Real.exp_add]; exact congrArg₂ _ sp1 sp2
      _ ≤ Real.exp (Real.log (2 * n) + B) := Real.exp_le_exp.2 hexp
      _ = _ := by rw [Real.exp_add, Real.exp_log (by positivity)]
  have h5 := hprod.trans e3
  rw [le_div_iff₀ hn0]
  refine le_of_mul_le_mul_left ?_ hn0
  linarith

end CriticalFK.P264
