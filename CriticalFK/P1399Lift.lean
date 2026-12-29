import CriticalFK.P572
import CriticalFK.P574Facts

/-! P1399: integrals against the biased lift cost `e^{O(N)}` times the largest integral of the
original law at fixed bases. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Classical
namespace CriticalFK.P1399
open I01

theorem lift_support (c : S20.ScaleParameters) (buffers : S19.Buffers)
    (s : ℕ → S20.LargeParameters) (interval : ℕ → ℕ) (hs : S20.AdmissibleSequence c s)
    (hf : PersistentFailure c buffers s interval) (n : ℕ) :
    ∀ᵐ z ∂S20.liftedLaw c (helperExperiment c buffers s interval) n,
      ∀ i, z.2 i ∈ mainCandidates c (s n) (interval n) := by
  have hv := P398.valid_facts hs.1
  have ht : 0 < c.exponents.tau := by
    have he := hs.1.1
    unfold S19.Exponents.Admissible at he
    linarith [he.1]
  have hB : 0 < c.failureExponent := hs.1.2.2.2.2.2.1
  have hN : (0 : ℝ) ≤ (s n).N := Nat.cast_nonneg _
  have h := (P395.E10_1_of (helperLaw c.moment (s n).p)
    (S20.liftEvent c (helperExperiment c buffers s interval) n)
    ((helperExperiment c buffers s interval).bad n) (mainCandidates c (s n) (interval n)) c.moment
    (c.failureExponent * (s n).N) (c.exponents.tau * (c.exponents.b - 1) * (s n).N)
    MeasurableSet.of_discrete (fun t => MeasurableSet.of_discrete)
    (fun z => mainBad_candidates _ _ _ _ z.main) (by positivity)
    (mul_nonneg (mul_nonneg ht.le (by linarith [hv.2.1])) hN)
    (by rw [← neg_mul, P572.event_mass]; exact hf n) (fun z hz => hz)).2.2.2.2
  exact h.mono fun z hz i => mainBad_candidates _ _ _ _ z.1.main (hz.2 i)

theorem lift_integral (c : S20.ScaleParameters) (buffers : S19.Buffers)
    (s : ℕ → S20.LargeParameters) (interval : ℕ → ℕ) (hs : S20.AdmissibleSequence c s)
    (hf : PersistentFailure c buffers s interval) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n in atTop,
      ∀ (Φ : HelperSample × (Fin c.moment → ℤ) → ℝ≥0∞) (β : ℝ≥0∞),
        (∀ t, ∫⁻ x, Φ (x, t) ∂helperLaw c.moment (s n).p ≤ β) →
        ∫⁻ z, Φ z ∂S20.liftedLaw c (helperExperiment c buffers s interval) n ≤
          ENNReal.ofReal (Real.exp (A * (s n).N)) * β := by
  have hv := P398.valid_facts hs.1
  have hB : 0 < c.failureExponent := hs.1.2.2.2.2.2.1
  have hb : 0 < c.exponents.b - 1 := by linarith [hv.2.1]
  have he := hs.1.1
  unfold S19.Exponents.Admissible at he
  have ht : 0 < c.exponents.tau := by linarith [he.1]
  refine ⟨c.failureExponent + c.moment * (2 + (c.exponents.b - 1)), by positivity, ?_⟩
  filter_upwards [hs.2.2.2.1.eventually_ge_atTop 1, P398.units hs 0] with n hN hu Φ β hβ
  have hN' : (1:ℝ) ≤ (s n).N := by exact_mod_cast hN
  have hT : 0 < (s n).T := (hu 0 le_rfl (by nlinarith)).1
  set cand := mainCandidates c (s n) (interval n)
  set T : Finset (Fin c.moment → ℤ) := Fintype.piFinset fun _ => cand with hTdef
  set P := helperLaw c.moment (s n).p
  set Q := S20.liftedLaw c (helperExperiment c buffers s interval) n
  have hP : IsProbabilityMeasure P := P572.helper_prob _ _
  have h1 : Q ≤ ENNReal.ofReal (Real.exp (c.failureExponent * (s n).N)) • P.prod Measure.count := by
    refine (P572.helper_lift c buffers s interval hs hf n).2.trans ?_
    refine Measure.le_iff'.2 fun A => ?_
    simp only [Measure.smul_apply, smul_eq_mul]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) _
    have : 0 ≤ (c.moment : ℝ) * (c.exponents.tau * (c.exponents.b - 1) * (s n).N) := by positivity
    linarith
  have hc : ((T.card : ℕ) : ℝ) ≤ Real.exp (c.moment * (2 + (c.exponents.b - 1)) * (s n).N) := by
    have h2 := P574.candidates_card c (s n) (interval n) hv.2.1.le hT
    have h3 : (cand.card : ℝ) ≤ Real.exp ((2 + (c.exponents.b - 1)) * (s n).N) := by
      refine h2.trans ?_
      rw [add_mul, Real.exp_add]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      linarith [Real.add_one_le_exp (2 * ((s n).N : ℝ))]
    rw [hTdef, Fintype.card_piFinset_const]
    push_cast
    calc (cand.card : ℝ)^c.moment ≤ Real.exp ((2 + (c.exponents.b - 1)) * (s n).N)^c.moment := by gcongr
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
  calc ∫⁻ z, Φ z ∂Q = ∫⁻ z, (if z.2 ∈ T then Φ z else 0) ∂Q := by
        refine lintegral_congr_ae ((lift_support c buffers s interval hs hf n).mono fun z hz => ?_)
        exact (ite_eq_left (Fintype.mem_piFinset.2 hz)).symm
    _ ≤ ∫⁻ z, (if z.2 ∈ T then Φ z else 0)
          ∂(ENNReal.ofReal (Real.exp (c.failureExponent * (s n).N)) • P.prod Measure.count) :=
        lintegral_mono' h1 le_rfl
    _ = ENNReal.ofReal (Real.exp (c.failureExponent * (s n).N)) *
          ∑' t, ∫⁻ x, (if t ∈ T then Φ (x, t) else 0) ∂P := by
        rw [lintegral_smul_measure, lintegral_prod_symm' _ (measurable_of_countable _), lintegral_count,
          smul_eq_mul]
    _ ≤ ENNReal.ofReal (Real.exp (c.failureExponent * (s n).N)) * ((T.card : ℝ≥0∞) * β) := by
        refine mul_le_mul_right ?_ _
        rw [tsum_eq_sum (s := T) fun t ht => by simp [ht]]
        refine (Finset.sum_le_card_nsmul T _ β fun t ht => ?_).trans (by rw [nsmul_eq_mul])
        simpa [ht] using hβ t
    _ ≤ _ := by
        rw [← mul_assoc]
        refine mul_le_mul_left ?_ _
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [add_mul, Real.exp_add]
        exact mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le

end CriticalFK.P1399
