import CriticalFK.P53PinnedLaws
import CriticalFK.P42Circle
import IGBlueprint.Lib.N76_1FinGood
import IGBlueprint.Lib.N76_1FinChart

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P53
open S01 Lib.N76_1Fin Lib.N76_1CirclePatch

theorem circleGood_shift {U : Window} {h : Fld U} (H : CircleGood h) (c : ℝ) :
    CircleGood (shift h c) := by
  apply RawTo.circleGood (q := fun p => quantumCircle h p.1 p.2 + c)
  refine ⟨H.2.add continuousOn_const, fun z r hz => ?_⟩
  apply ((H.1 z r hz).add_const c).congr'
  filter_upwards [eventually_ball hz.1 hz.2] with n hn
  rw [MoT.S03F1.shift_eval, (MoT.S03A2.test_facts hz.1 hn).2.1, mul_one]

theorem circleGood_restrict {U V : Window} (hVU : V ≤ U)
    {h : Fld U} (H : CircleGood h) : CircleGood (restrictField V h) := by
  apply RawTo.circleGood (q := fun p => quantumCircle h p.1 p.2)
  refine ⟨H.2.mono (fun p hp => ⟨hp.1, hp.2.trans hVU⟩), fun z r hz => ?_⟩
  apply (H.1 z r ⟨hz.1, hz.2.trans hVU⟩).congr'
  filter_upwards [eventually_ball hz.1 hz.2] with n hn
  rw [Lib.N2_3R.restrictField_apply hVU]
  congr 1
  ext w
  rw [MoT.S03F1.asTest_apply hVU, circleTest_apply hz.1 hn,
    circleTest_apply hz.1 (hn.trans hVU)]

theorem circleGood_patch {U : Window} {h : Fld U} (H : CircleGood h) :
    CirclePatch h (points U) := (show RawTo h _ from ⟨H.2, H.1⟩).patch Subset.rfl

theorem disk_circleGood (z : ℂ) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ h ∂diskLaw z r, CircleGood h :=
  (step_chart (diskWindow z r) Metric.isBounded_ball).mono fun _ hh => (raw_id hh).circleGood

theorem circleGood_pair_integrable {U : Window} {h : Fld U} (H : CircleGood h)
    (φ : C(ℂ, ℝ)) (hφ : TestIn U φ) {ε : ℝ} (hε : 0 < ε)
    (hfit : ∀ z ∈ tsupport φ, Metric.closedBall z ε ⊆ points U) :
    Integrable (fun z => φ z * ε ^ 2 * Real.exp (2 * quantumCircle h z ε)) ∧
    Integrable (fun z => φ z * (2 * Real.log (1 / ε) - quantumCircle h z ε) *
      ε ^ 2 * Real.exp (2 * quantumCircle h z ε)) := by
  have hc : ContinuousOn (fun z => quantumCircle h z ε) (tsupport φ) :=
    H.2.comp (f := fun z : ℂ => (z, ε))
      (continuous_id.prodMk continuous_const).continuousOn
      (fun z hz => ⟨hε, hfit z hz⟩)
  constructor
  · apply P42.integrable_supported hφ.1
      ((φ.continuous.continuousOn.mul_const _).mul ((hc.const_mul 2).rexp))
    intro z hz
    simp [image_eq_zero_of_notMem_tsupport hz]
  · apply P42.integrable_supported hφ.1
      (((φ.continuous.continuousOn.mul (continuousOn_const.sub hc)).mul_const _).mul
        ((hc.const_mul 2).rexp))
    intro z hz
    simp [image_eq_zero_of_notMem_tsupport hz]

theorem ae_pair_integrable {U : Window} {P : Measure (Fld U)}
    (H : ∀ᵐ h ∂P, CircleGood h) (φ : C(ℂ, ℝ)) (hφ : TestIn U φ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ h ∂P,
      Integrable (fun z => φ z * ε ^ 2 * Real.exp (2 * quantumCircle h z ε)) ∧
      Integrable (fun z => φ z * (2 * Real.log (1 / ε) - quantumCircle h z ε) *
        ε ^ 2 * Real.exp (2 * quantumCircle h z ε)) := by
  filter_upwards [P42.eventually_fit hφ.1 hφ.2, self_mem_nhdsWithin] with ε he hp
  exact H.mono fun h hh => circleGood_pair_integrable hh φ hφ hp
    (fun z hz => (Metric.closedBall_subset_closedBall (by linarith [show 0 < ε from hp] : ε ≤ 2 * ε)).trans (he z hz))

theorem measurable_additivePair (U : Window) (ε : ℝ) (φ : C(ℂ, ℝ)) :
    Measurable (fun h : Fld U => additivePair h ε φ) := by
  have hq : Measurable fun p : Fld U × ℂ => quantumCircle p.1 p.2 ε :=
    (Lib.N76_1Readings.measurable_quantumCircle U).comp
      (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  exact (((φ.continuous.measurable.comp measurable_snd).mul_const (ε ^ 2)).mul
    ((hq.const_mul 2).exp)).stronglyMeasurable.integral_prod_right'.measurable

theorem measurable_derivativePair (U : Window) (ε : ℝ) (φ : C(ℂ, ℝ)) :
    Measurable (fun h : Fld U => derivativePair h ε φ) := by
  have hq : Measurable fun p : Fld U × ℂ => quantumCircle p.1 p.2 ε :=
    (Lib.N76_1Readings.measurable_quantumCircle U).comp
      (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  exact ((((φ.continuous.measurable.comp measurable_snd).mul
    ((measurable_const : Measurable (fun _ : Fld U × ℂ => 2 * Real.log (1 / ε))).sub hq)).mul_const
      (ε ^ 2)).mul ((hq.const_mul 2).exp)).stronglyMeasurable.integral_prod_right'.measurable

theorem pair_restrict {U V : Window} (hVU : V ≤ U) (φ : C(ℂ, ℝ))
    (hφ : TestIn V φ) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ h : Fld U,
      additivePair (restrictField V h) ε φ = additivePair h ε φ ∧
      derivativePair (restrictField V h) ε φ = derivativePair h ε φ := by
  filter_upwards [P42.eventually_fit hφ.1 hφ.2, self_mem_nhdsWithin] with ε he hp h
  constructor <;> apply integral_congr_ae <;> apply ae_of_all <;> intro z
  all_goals
    by_cases hz : z ∈ tsupport φ
    · dsimp only
      rw [MoT.S03A2.qc_window hVU h hp (he z hz)]
    · simp [image_eq_zero_of_notMem_tsupport hz]

end CriticalFK.P53
