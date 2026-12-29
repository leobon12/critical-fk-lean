import CriticalFK.P52Sequence
import CriticalFK.P52LocalCircle
import CriticalFK.P42Multiplication

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P52
open S01 MoT.S03A2 MoT.Anc

theorem circleGood_empty {U : Window} (hU : points U = ∅) (h : Fld U) :
    Lib.N76_1Fin.CircleGood h := by
  have hn {z : ℂ} {r : ℝ} (hr : 0 < r)
      (hf : Metric.closedBall z r ⊆ points U) : False := by
    have hz := hf (Metric.mem_closedBall_self hr.le)
    simpa only [hU, mem_empty_iff_false] using hz
  exact ⟨fun _ _ hp => (hn hp.1 hp.2).elim, fun _ hp => (hn hp.1 hp.2).elim⟩

theorem circleCeiling_empty {U : Window} (hU : points U = ∅) (h : Fld U) :
    CircleCeiling h := by
  intro K hK hKU
  have he : K = ∅ := subset_empty_iff.mp (hU ▸ hKU)
  subst K
  exact ⟨0, Eventually.of_forall fun _ _ hz => hz.elim⟩

theorem densityMeasure_empty {U : Window} (hU : points U = ∅) (f : ℂ → ℝ) :
    densityMeasure U f = 0 := by simp [densityMeasure, hU]

theorem dom_exists_circleSequenceGood (H : L2_2) (HC : U2_1_Ceiling)
    {z : ℂ} {r : ℝ} {P : Measure (Fld (ballW z r))} (HD : DomGFF (ballW z r) P)
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝[>] 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ h ∂P, CircleSequenceGood (a ∘ ns) h := by
  by_cases hr : 0 < r
  · obtain ⟨ns, hns, hn⟩ := disk_exists_circleSequenceGood H HC z hr ha
    exact ⟨ns, hns, circleSequenceGood_dom (ha.comp hns.tendsto_atTop) hn HD⟩
  · have he : points (ballW z r) = ∅ := Metric.ball_eq_empty.mpr (le_of_not_gt hr)
    refine ⟨id, strictMono_id, ?_⟩
    filter_upwards [P47.criticalGood_dom (diskStatement H) HD] with h hh
    refine ⟨circleGood_empty he h, circleCeiling_empty he h, hh, ?_, ?_⟩
    · simp only [scaledMeasure, densityMeasure_empty he]
      exact ⟨by simp, by simp, fun _ _ _ _ => tendsto_const_nhds⟩
    · rw [P47.measure_eq_zero_of_empty he (P47.criticalChaos_local h)]
      simp only [positiveMeasure, densityMeasure_empty he]
      exact ⟨by simp, by simp, fun _ _ _ _ => tendsto_const_nhds⟩

theorem localWeak_density_of_subseq {U : Window} {P : Measure (Fld U)}
    [IsFiniteMeasure P] {m : ℝ → Fld U → Measure ℂ} {M : Fld U → Measure ℂ}
    (hm : ∀ ε, Measurable (m ε)) (hM : Measurable M)
    (hs : ∀ a : ℕ → ℝ, Tendsto a atTop (𝓝[>] 0) →
      ∃ ns : ℕ → ℕ, StrictMono ns ∧
        ∀ᵐ h ∂P, Vg (points U) (fun n => m (a (ns n)) h) (M h)) :
    LocalWeakInProbability P (𝓝[>] (0 : ℝ)) U m M := by
  intro φ hφ
  refine ⟨fun ε => (P47.measurable_integral_measure (hm ε) φ.continuous.measurable).aemeasurable,
    (P47.measurable_integral_measure hM φ.continuous.measurable).aemeasurable, ?_⟩
  apply P42.inMeasure_of_subseq
    (fun ε => (P47.measurable_integral_measure (hm ε) φ.continuous.measurable).aemeasurable)
  intro a ha
  obtain ⟨ns, hns, hn⟩ := hs a ha
  exact ⟨ns, hns, hn.mono fun h hh => hh.2.2 φ φ.continuous hφ.1 hφ.2⟩

theorem localWeak_density_dom (H : L2_2) (HC : U2_1_Ceiling)
    {z : ℂ} {r : ℝ} {P : Measure (Fld (ballW z r))} [IsFiniteMeasure P]
    (HD : DomGFF (ballW z r) P) :
    LocalWeakInProbability P (𝓝[>] (0 : ℝ)) (ballW z r) scaledMeasure (fun _ => 0) ∧
    LocalWeakInProbability P (𝓝[>] (0 : ℝ)) (ballW z r) positiveMeasure criticalChaos := by
  constructor
  · apply localWeak_density_of_subseq (measurable_scaledMeasure _) measurable_const
    intro a ha
    obtain ⟨ns, hns, hn⟩ := dom_exists_circleSequenceGood H HC HD ha
    exact ⟨ns, hns, hn.mono fun h hh => hh.2.2.2.1⟩
  · apply localWeak_density_of_subseq (measurable_positiveMeasure _) (P47.measurable_criticalChaos _)
    intro a ha
    obtain ⟨ns, hns, hn⟩ := dom_exists_circleSequenceGood H HC HD ha
    exact ⟨ns, hns, hn.mono fun h hh => hh.2.2.2.2⟩

theorem localCircle_dom (H : L2_2) (HC : U2_1_Ceiling)
    {z : ℂ} {r : ℝ} {P : Measure (Fld (ballW z r))} (HD : DomGFF (ballW z r) P) :
    ∀ᵐ h ∂P, LocalCircleContinuous h ∧ CircleCeiling h := by
  have ha : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, Eventually.of_forall fun n => by change (0 : ℝ) < 1 / ((n : ℝ) + 1); positivity⟩
    exact tendsto_const_nhds.div_atTop
      (tendsto_atTop_mono (fun _ => by linarith) tendsto_natCast_atTop_atTop)
  obtain ⟨ns, hns, hn⟩ := dom_exists_circleSequenceGood H HC HD ha
  exact hn.mono fun h hh =>
    ⟨fun K hK hKU => circle_continuous_compact (P53.circleGood_patch hh.1) hK hKU, hh.2.1⟩

#print axioms localWeak_density_dom
end CriticalFK.P52
