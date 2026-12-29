import CriticalFK.P574Marginal
import CriticalFK.P509Admissible
import CriticalFK.I01StatementsActual11

/-! P572: the balanced disk with the tapes of the helpers is a probability space over the
main sample, and the law seen from random bad times is compared with the original law
(pp. 181-182, 209). No hypotheses. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Classical
namespace CriticalFK.P572
open I01 F14 S08

instance helper_prob (d p : ℕ) : IsProbabilityMeasure (helperLaw d p) := by
  have h1 : IsProbabilityMeasure (finiteBalancedLaw p) := P509.MainProbability_of p
  refine ⟨?_⟩
  rw [← h1.measure_univ, ← P574.helper_marginal d p,
    Measure.map_apply (measurable_of_countable _) .univ, preimage_univ]

theorem HelperProbability_of : CriticalFK.I01.HelperProbability := fun d p =>
  ⟨helper_prob d p, P574.helper_marginal d p⟩

theorem HelperLiftMarginal_of : CriticalFK.I01.HelperLiftMarginal := P574.HelperLiftMarginal_of

/-- The event of the enlarged experiment has the probability of the main event. -/
theorem event_mass (c : S20.ScaleParameters) (buffers : S19.Buffers)
    (s : ℕ → S20.LargeParameters) (interval : ℕ → ℕ) (n : ℕ) :
    helperLaw c.moment (s n).p (S20.liftEvent c (helperExperiment c buffers s interval) n) =
      finiteBalancedLaw (s n).p (S20.liftEvent c (mainExperiment c buffers s interval) n) := by
  rw [← P574.helper_marginal c.moment (s n).p,
    Measure.map_apply (measurable_of_countable _) .of_discrete]
  rfl

/-- (10.1) for the enlarged experiment: the lifted law is a probability measure, and its
density with respect to the original law times counting measure is at most
`exp (B'N - d tau (b-1) N)`. -/
theorem helper_lift (c : S20.ScaleParameters) (buffers : S19.Buffers)
    (s : ℕ → S20.LargeParameters) (interval : ℕ → ℕ) (hs : S20.AdmissibleSequence c s)
    (hf : PersistentFailure c buffers s interval) (n : ℕ) :
    IsProbabilityMeasure (S20.liftedLaw c (helperExperiment c buffers s interval) n) ∧
    S20.liftedLaw c (helperExperiment c buffers s interval) n ≤
      ENNReal.ofReal (Real.exp (c.failureExponent * (s n).N -
        c.moment * (c.exponents.tau * (c.exponents.b - 1) * (s n).N))) •
          (helperLaw c.moment (s n).p).prod Measure.count := by
  have hv := hs.1
  have he := hv.1
  unfold S19.Exponents.Admissible at he
  have hb : 1 < c.exponents.b := he.2.2.2.2.2.2.2.1.trans he.2.2.2.2.2.2.2.2.1
  have ht : 0 < c.exponents.tau := by linarith [he.1]
  have hB : 0 < c.failureExponent := hv.2.2.2.2.2.1
  have hN : (0 : ℝ) ≤ (s n).N := Nat.cast_nonneg _
  obtain ⟨h1, -, h3, h4, -⟩ := P395.E10_1_of (helperLaw c.moment (s n).p)
    (S20.liftEvent c (helperExperiment c buffers s interval) n)
    ((helperExperiment c buffers s interval).bad n) (mainCandidates c (s n) (interval n)) c.moment
    (c.failureExponent * (s n).N) (c.exponents.tau * (c.exponents.b - 1) * (s n).N)
    MeasurableSet.of_discrete (fun t => MeasurableSet.of_discrete)
    (fun z => mainBad_candidates _ _ _ _ z.main) (by positivity)
    (mul_nonneg (mul_nonneg ht.le (by linarith)) hN)
    (by rw [← neg_mul, event_mass]; exact hf n) (fun z hz => hz)
  refine ⟨h1, h3.le.trans ?_⟩
  rw [← withDensity_const]
  exact withDensity_mono (Eventually.of_forall h4)

theorem HelperLiftProbability_of : CriticalFK.I01.HelperLiftProbability :=
  fun c buffers s interval _ hs hf n => (helper_lift c buffers s interval hs hf n).1

/-- `labelPath` has the increments of the main path, so their law is the main one. -/
theorem increments_law (d p m : ℕ) :
    (helperLaw d p).map (fun z => fun i : Fin m => fun a =>
      labelPath z.main (i.val+1) a - labelPath z.main i.val a) =
    (finiteBalancedLaw p).map (fun z => fun i : Fin m => fun a =>
      z.path (i.val+1) a - z.path i.val a) := by
  rw [← P574.helper_marginal d p,
    Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  refine congrArg (fun F => Measure.map F (helperLaw d p)) ?_
  funext z i a
  exact labelPath_difference z.main _ _ a

theorem HelperRawAdmissible_of : CriticalFK.I01.HelperRawAdmissible := by
  intro c buffers s interval _ hs hf
  obtain ⟨n₀, h1, -, ⟨C, hC, h3⟩, h4, ⟨D, hD, h5⟩⟩ :=
    P509.MainRawAdmissible_of c buffers s interval hs hf
  refine ⟨n₀, h1, fun n => ⟨helper_prob _ _, measurable_of_countable _,
    fun t => MeasurableSet.of_discrete⟩, ⟨C, hC, fun n => ⟨fun z => (h3 n).1 z.main, (h3 n).2⟩⟩,
    fun n => (h4 n).trans_eq (event_mass c buffers (fun n => s (n+n₀))
      (fun n => interval (n+n₀)) n).symm, ⟨D, hD, fun n => ?_⟩⟩
  exact (increments_law c.moment (s (n+n₀)).p _).trans_le (h5 n)

theorem E11_19_helpers_of : CriticalFK.I01.E11_19_helpers := by
  intro c buffers s interval hs hf n _ p _ E hE
  have h := hE.trans ((helper_lift c buffers s interval hs hf n).2 E)
  rw [Measure.smul_apply, smul_eq_mul] at h
  set x : ℝ := c.failureExponent * (s n).N -
    c.moment * (c.exponents.tau * (c.exponents.b - 1) * (s n).N) with hx
  have h2 : ((c.moment : ℝ) * c.exponents.tau * (c.exponents.b - 1) - c.failureExponent) *
      (s n).N = -x := by rw [hx]; ring
  rw [h2, mul_comm p, ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine (mul_le_mul' le_rfl h).trans_eq ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel,
    Real.exp_zero, ENNReal.ofReal_one, one_mul]

end CriticalFK.P572
