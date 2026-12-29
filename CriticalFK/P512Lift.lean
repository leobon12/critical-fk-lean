import CriticalFK.P512Word
import CriticalFK.P509Grid

/-! P512: the biased lift of the main experiment, and the size of the units near the base. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P512
open I01 S08 P574 P576

variable {c : S20.ScaleParameters} {buffers : S19.Buffers} {s : ℕ → S20.LargeParameters}
  {interval : ℕ → ℕ}

/-- Units at the levels are far smaller than the distance of the base to both ends. -/
lemma units_inner (hs : S20.AdmissibleSequence c s) (h : ℤ) {M : ℝ} (hM : 1 ≤ M) :
    ∀ᶠ n in atTop, ∀ i ∈ S20.logLevels c (s n),
      M * unitAt c (s n) h i ≤ (s n).T * Real.exp (-c.exponents.a * (s n).N) := by
  obtain ⟨-,hlog⟩ := log_ratio hs
  have hl : 0 < Real.log c.shellRatio := (Real.log_pos (by norm_num)).trans_le hlog
  have ha : 0 < c.aPlus - c.exponents.a := sub_pos.mpr hs.1.2.1
  have hN : Tendsto (fun n => (c.aPlus - c.exponents.a) * ((s n).N : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp hs.2.2.2.1).const_mul_atTop ha
  filter_upwards [hN.eventually_ge_atTop (|Real.log c.shellRatio * h| + Real.log M)] with n h2 i hi
  have hi1 : c.aPlus * (s n).N ≤ Real.log c.shellRatio * i := by
    have := (div_le_iff₀ hl).mp (Int.ceil_le.mp (Finset.mem_Icc.mp hi).1); linarith
  have h3 := neg_abs_le (Real.log c.shellRatio * h)
  have hM0 : 0 < M := by linarith
  have hT : 0 ≤ (s n).T := (P509.T_pos _).le
  calc M * unitAt c (s n) h i
      = (s n).T * Real.exp (Real.log M + -(Real.log c.shellRatio * ((i + h : ℤ) : ℝ))) := by
        rw [Real.exp_add, Real.exp_log hM0, unitAt, S20.tangentTime]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by push_cast; linarith)) hT

/-- The lift costs an exponential of `N`; only tuples of tested times count. -/
lemma lift_main (hs : S20.AdmissibleSequence c s) (hf : PersistentFailure c buffers s interval) :
    ∃ c₀ : ℝ, 0 ≤ c₀ ∧ ∀ᶠ n in atTop,
      let E := mainExperiment c buffers s interval
      IsProbabilityMeasure (S20.liftedLaw c E n) ∧
      ∀ (B : Set (FiniteBalancedSample × (Fin c.moment → ℤ))) (β : ℝ≥0∞),
        (∀ t, (∀ i, t i ∈ mainCandidates c (s n) (interval n)) →
          finiteBalancedLaw (s n).p {x | (x,t) ∈ B} ≤ β) →
        S20.liftedLaw c E n B ≤ ENNReal.ofReal (Real.exp (c₀ * (s n).N)) * β := by
  have hv := P398.valid_facts hs.1
  have hfe : 0 < c.failureExponent := hs.1.2.2.2.2.2.1
  have hb : 0 < c.exponents.b - 1 := by linarith [hv.2.1]
  refine ⟨c.failureExponent + c.moment * (3 + (c.exponents.b - 1)), by positivity, ?_⟩
  filter_upwards [hs.2.2.2.1.eventually_ge_atTop 1] with n hN
  intro E
  have hN' : (1:ℝ) ≤ (s n).N := by exact_mod_cast hN
  have hPr : IsProbabilityMeasure (finiteBalancedLaw (s n).p) := P509.MainProbability_of _
  have h4 := hf n
  have hPE : finiteBalancedLaw (s n).p (S20.liftEvent c E n) ≠ 0 := fun h0 => by
    rw [show finiteBalancedLaw (s n).p (S20.liftEvent c (mainExperiment c buffers s interval) n)
      = 0 from h0] at h4
    exact absurd h4 (not_le.mpr (ENNReal.ofReal_pos.mpr (Real.exp_pos _)))
  have hne : ∀ x ∈ S20.liftEvent c E n, (E.bad n x).Nonempty := fun x hx => by
    have : (0:ℝ) < ((E.bad n x).card : ℝ) := (Real.exp_pos _).trans hx
    exact Finset.card_pos.mp (by exact_mod_cast this)
  refine ⟨P395.lift_prob (P := finiteBalancedLaw (s n).p) .of_discrete (fun _ => .of_discrete)
      hne hPE, fun B β hβ => ?_⟩
  set B' := B ∩ {q | ∀ i, q.2 i ∈ mainCandidates c (s n) (interval n)}
  have hsupp : S20.liftedLaw c E n B ≤ S20.liftedLaw c E n B' := by
    refine measure_mono_ae ?_
    filter_upwards [P395.lift_support (P := finiteBalancedLaw (s n).p) (d := c.moment)
      (E := S20.liftEvent c E n) (bad := E.bad n) .of_discrete (fun _ => .of_discrete) hPE]
      with q hq hqB
    exact ⟨hqB,fun i => mainBad_candidates _ _ _ _ _ (hq.2 i)⟩
  refine hsupp.trans ((lift_le (finiteBalancedLaw (s n).p) (E.candidates n) c.moment .of_discrete
      (fun _ => .of_discrete) (fun x => mainBad_candidates _ _ _ _ _) hne hPE .of_discrete
      (β := β) fun t => ?_).trans (mul_le_mul_left ?_ _))
  · by_cases ht : ∀ i, t i ∈ mainCandidates c (s n) (interval n)
    · exact (measure_mono fun x hx => hx.1).trans (hβ t ht)
    · have : {x | (x,t) ∈ B'} = ∅ := eq_empty_of_forall_notMem fun x hx => ht hx.2
      rw [this, measure_empty]; exact zero_le
  have e1 : (finiteBalancedLaw (s n).p (S20.liftEvent c E n))⁻¹ ≤
      ENNReal.ofReal (Real.exp (c.failureExponent * (s n).N)) := by
    refine (ENNReal.inv_le_inv.mpr h4).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg]
    congr 2; ring
  have e2 : ((E.candidates n).card : ℝ≥0∞) ≤
      ENNReal.ofReal (Real.exp ((3 + (c.exponents.b - 1)) * (s n).N)) := by
    rw [← ENNReal.ofReal_natCast]
    refine ENNReal.ofReal_le_ofReal ((P509.candidate_card c (s n) (interval n) hv.2.1.le).trans ?_)
    rw [add_mul, Real.exp_add]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have := Real.add_one_le_exp (3 * ((s n).N : ℝ))
    nlinarith
  calc _ ≤ ENNReal.ofReal (Real.exp (c.failureExponent * (s n).N)) *
        ENNReal.ofReal (Real.exp ((3 + (c.exponents.b - 1)) * (s n).N)) ^ c.moment := by gcongr
    _ = _ := by
      rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2; ring

lemma typical_prob_main (hs : S20.AdmissibleSequence c s)
    (hf : PersistentFailure c buffers s interval) :
    ∀ᶠ n in atTop,
      IsProbabilityMeasure (S20.typicalLaw c (mainExperiment c buffers s interval) n) := by
  obtain ⟨c₀,-,h⟩ := lift_main hs hf
  obtain ⟨-,hlog⟩ := log_ratio hs
  have hl0 : 0 < Real.log c.shellRatio := (Real.log_pos (by norm_num)).trans_le hlog
  have hc₁0 : 0 < (c.bMinus - c.aPlus) / Real.log c.shellRatio :=
    div_pos (sub_pos.mpr hs.1.2.2.1) hl0
  have hN : Tendsto (fun n => (c.bMinus - c.aPlus) / Real.log c.shellRatio * ((s n).N : ℝ))
      atTop atTop := (tendsto_natCast_atTop_atTop.comp hs.2.2.2.1).const_mul_atTop hc₁0
  filter_upwards [h, hN.eventually_gt_atTop 1] with n h1 h2
  have h3 := levels_lower c (s n)
  have h4 : (0:ℝ) < (S20.logLevels c (s n)).card := by linarith
  have h5 : (S20.logLevels c (s n)).Nonempty := Finset.card_pos.mp (by exact_mod_cast h4)
  have := h1.1
  have := P395.uniformOn_prob h5
  unfold S20.typicalLaw
  change IsProbabilityMeasure ((S20.liftedLaw c _ n).prod
    (S20.uniformOn (S20.logLevels c (s n))))
  infer_instance

end CriticalFK.P512
