import CriticalFK.P163SequenceLaws
import CriticalFK.P163FinitePath
import CriticalFK.P163Endpoint
import CriticalFK.P163CornerPrefix

/-! Surviving observations are read from the exact full-sequence marginals. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P163
open S08 F14

lemma measurable_sequencePath (P : ℝ) (b : SideLengths) : Measurable (sequencePath P b) :=
  (P162.measurable_rawSequencePath P _).comp P162.measurable_sequenceMove

lemma survives_mono {m n : ℕ} (hmn : m ≤ n) : survives n ⊆ survives m := by
  intro w hw i
  exact hw (Fin.castLE hmn i)

lemma sequenceMove_read {n : ℕ} {w : PeelingSequence} (hw : w ∈ survives n) :
    (fun i : Fin n => sequenceMove w i) = fun i => forgetStep (wordRead n w i) := by
  funext i
  have hi := hw i
  cases he : w i with
  | none => simp [he] at hi
  | some a => simp [sequenceMove, wordRead, he]

theorem surviving_prefix_law (h1 : S08.L5_10b) {P : ℝ} (hP : 1 < P)
    (b : SideLengths) (h : ℝ≥0) :
    ((peelingSequenceLaw b).restrict (survives ⌊F05.peelingTime P * (h : ℝ)⌋₊)).map
      (fun w => stopVector h (sequencePath P b w)) = peelingPathLaw P b h := by
  let N := ⌊F05.peelingTime P * (h : ℝ)⌋₊
  have he : ∀ᵐ w ∂(peelingSequenceLaw b).restrict (survives N),
      stopVector h (sequencePath P b w) =
        scaledWordPath P (scaledStart P b) (fun i => forgetStep (wordRead N w i)) := by
    filter_upwards [ae_restrict_mem (measurableSet_survives N)] with w hw
    change stopVector h (rawSequencePath P (scaledStart P b) (sequenceMove w)) = _
    rw [← raw_prefix hP, sequenceMove_read hw]
  rw [Measure.map_congr he]
  have := countable_step
  have hf : Measurable (fun w : Fin N → Step => fun i => forgetStep (w i)) :=
    measurable_of_countable _
  unfold peelingPathLaw peelingIncrementLaw
  rw [← surviving_word_law (h1.2.2.1 b),
    Measure.map_map hf (measurable_wordRead N),
    Measure.map_map (measurable_scaledWordPath _ _ _) (hf.comp (measurable_wordRead N))]
  rfl

def peelingObservation (P : ℝ) (b : SideLengths) (h : ℝ≥0)
    (F : VectorPath → ℝ) (w : PeelingSequence) : ℝ :=
  (survives ⌊F05.peelingTime P * (h : ℝ)⌋₊).indicator
    (fun w => F (stopVector h (sequencePath P b w))) w

def cornerObservation (h : ℝ≥0) (F : VectorPath → ℝ) (v : S07.CornerPath) : ℝ :=
  {v : S07.CornerPath | (h : ℝ≥0∞) < v.1}.indicator
    (fun v => F (stopVector h (vectorVersion v.2))) v

lemma measurable_peelingObservation (P : ℝ) (b : SideLengths) (h : ℝ≥0)
    {F : VectorPath → ℝ} (hF : Measurable F) : Measurable (peelingObservation P b h F) :=
  ((hF.comp (P162.measurable_stopVector h)).comp
    (measurable_sequencePath P b)).indicator (measurableSet_survives _)

lemma measurable_cornerObservation (h : ℝ≥0) {F : VectorPath → ℝ}
    (hF : Measurable F) : Measurable (cornerObservation h F) :=
  ((hF.comp (P162.measurable_stopVector h)).comp
    (P162.measurable_vectorVersion.comp measurable_snd)).indicator
      (measurableSet_lt measurable_const measurable_fst)

lemma integral_peelingObservation (h1 : S08.L5_10b) {P : ℝ} (hP : 1 < P)
    (b : SideLengths) (h : ℝ≥0) {F : VectorPath → ℝ} (hF : Measurable F) :
    (∫ w, peelingObservation P b h F w ∂peelingSequenceLaw b) =
      ∫ p, F p ∂peelingPathLaw P b h := by
  simp only [peelingObservation]
  rw [integral_indicator (measurableSet_survives _), ← surviving_prefix_law h1 hP]
  exact (integral_map ((P162.measurable_stopVector h).comp
    (measurable_sequencePath P b)).aemeasurable hF.aestronglyMeasurable).symm

lemma integral_cornerObservation (z : ℝ × ℝ) (h : ℝ≥0)
    {F : VectorPath → ℝ} (hF : Measurable F) :
    (∫ v, cornerObservation h F v ∂S07.cornerLaw z) =
      ∫ p, F p ∂cornerPrefixLaw z h := by
  simp only [cornerObservation]
  rw [integral_indicator (measurableSet_lt measurable_const measurable_fst), cornerPrefixLaw]
  exact (integral_map ((P162.measurable_stopVector h).comp
    (P162.measurable_vectorVersion.comp measurable_snd)).aemeasurable hF.aestronglyMeasurable).symm

#print axioms surviving_prefix_law
end CriticalFK.P163
