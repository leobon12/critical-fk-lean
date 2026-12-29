import CriticalFK.P163MarkedRecords
import CriticalFK.P163MarkSystem

/-! One exact coupling of the full source laws, along a single subsequence,
with all preterminal paths and jump marks matched almost surely. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P163
open S08

theorem local_coupling_of (h1 : S08.E5_1) (h2 : S08.L5_10e)
    (h3 : S07.L5_1) (h4 : S08.L5_10b) (h5 : S08.L5_10d)
    {P : ℕ → ℝ} {b : ℕ → SideLengths} {z : ℝ × ℝ} (hs : ConvergingStarts P b z) :
    LocalCoupling P b z := by
  obtain ⟨Q, hQ, hW, hV, hc⟩ := path_coupling h1 h2 h3 h4 hs
  let A : MarkTest → ℕ → Set ((ℕ → PeelingSequence) × S07.CornerPath) :=
    fun τ n => (fun x => x.1 n) ⁻¹' markBad (P n) (b n) τ
  have hA : ∀ τ n, MeasurableSet (A τ n) := fun τ n =>
    ((measurable_pi_apply n).comp measurable_fst) (measurableSet_markBad _ _ _)
  have h0 : ∀ τ, Tendsto (fun n => Q (A τ n)) atTop (𝓝 0) := by
    intro τ
    have he : ∀ n, Q (A τ n) = peelingSequenceLaw (b n) (markBad (P n) (b n) τ) := by
      intro n
      have hp : Measurable (fun x : (ℕ → PeelingSequence) × S07.CornerPath => x.1 n) :=
        (measurable_pi_apply n).comp measurable_fst
      rw [← hW n, Measure.map_apply hp
        (measurableSet_markBad _ _ _)]
    simp only [he]
    exact markBad_zero h1 h2 h4 h5 hs τ
  obtain ⟨ι, hι, hg⟩ := exists_ae_avoid hA h0
  let F : ((ℕ → PeelingSequence) × S07.CornerPath) →
      (ℕ → PeelingSequence) × S07.CornerPath := fun x => (fun n => x.1 (ι n), x.2)
  have hF : Measurable F := (Measurable.of_eval fun n =>
    (measurable_pi_apply (ι n)).comp measurable_fst).prodMk measurable_snd
  refine ⟨ι, hι, Q.map F, inferInstance, fun n => ?_, ?_, ?_⟩
  · have hp : Measurable (fun x : (ℕ → PeelingSequence) × S07.CornerPath => x.1 n) :=
      (measurable_pi_apply n).comp measurable_fst
    rw [Measure.map_map hp hF]
    exact hW (ι n)
  · rw [Measure.map_map measurable_snd hF]
    exact hV
  · apply (ae_map_iff hF.aemeasurable
      (measurableSet_marked h3 h4 (fun n => hs.1 (ι n)) (b ∘ ι))).2
    filter_upwards [hc, hg] with x hx hg
    exact marked_of_records (fun n => hs.1 (ι n)) (hs.2.1.comp hι.tendsto_atTop)
      hx.1 (hx.2.1.comp hι.tendsto_atTop) (fun n => hx.2.2.2 (ι n)) hg

#print axioms local_coupling_of
end CriticalFK.P163
