import CriticalFK.S01StatementsTransfer
import IGBlueprint.Lib.N4_1AmbientMean

/-! Absolute continuity transfers convergence in probability, including the
nonsequential parameter filters used for circle and near-critical limits. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
namespace CriticalFK.P53
open S01

theorem tendstoInMeasure_of_ac {Ω ι : Type} [MeasurableSpace Ω]
    {P Q : Measure Ω} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {l : Filter ι} [l.IsCountablyGenerated] {f : ι → Ω → ℝ} {g : Ω → ℝ}
    (hPQ : P ≪ Q) (hm : ∀ i, AEMeasurable (f i) Q)
    (H : TendstoInMeasure Q f l g) : TendstoInMeasure P f l g := by
  intro ε hε
  apply Filter.tendsto_iff_seq_tendsto.2
  intro a ha
  exact Lib.N4_1.ambient_tendstoInMeasure_of_ac hPQ
    (fun n => (hm (a n)).aestronglyMeasurable) (H.comp ha) ε hε

theorem localWeakInProbability_of_ac {Ω ι : Type} [MeasurableSpace Ω]
    {P Q : Measure Ω} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {l : Filter ι} [l.IsCountablyGenerated] {U : Window}
    {m : ι → Ω → Measure ℂ} {M : Ω → Measure ℂ}
    (hPQ : P ≪ Q) (H : LocalWeakInProbability Q l U m M) :
    LocalWeakInProbability P l U m M := by
  intro φ hφ
  obtain ⟨hm, hM, hc⟩ := H φ hφ
  exact ⟨fun i => (hm i).mono_ac hPQ, hM.mono_ac hPQ,
    tendstoInMeasure_of_ac hPQ hm hc⟩

end CriticalFK.P53
