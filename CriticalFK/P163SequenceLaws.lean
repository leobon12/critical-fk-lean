import CriticalFK.P163Projective
import CriticalFK.S08StatementsPeeling

/-! Finite surviving marked words are restrictions of the exact probability
law on absorbing sequences. In particular they are finite, with mass at most one. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P163
open S08 F14

def survives (n : ℕ) : Set PeelingSequence := {w | ∀ i : Fin n, (w i).isSome}

def wordRead (n : ℕ) (w : PeelingSequence) (i : Fin n) : Step :=
  (w i).getD (.face .left [])

lemma measurableSet_survives (n : ℕ) : MeasurableSet (survives n) := by
  unfold survives
  have he : {w : PeelingSequence | ∀ i : Fin n, (w i).isSome} =
      ⋂ i : Fin n, {w : PeelingSequence | (w i).isSome} := by ext; simp
  rw [he]
  exact MeasurableSet.iInter fun i : Fin n =>
    (measurable_pi_apply (i : ℕ) : Measurable (fun w : PeelingSequence => w i))
      (MeasurableSet.of_discrete (s := {a : Option Step | a.isSome}))

lemma measurable_wordRead (n : ℕ) : Measurable (wordRead n) := by
  apply Measurable.of_eval
  intro i
  exact (measurable_of_countable (fun a : Option Step => a.getD (.face .left []))).comp
    (measurable_pi_apply (i : ℕ))

lemma read_survives (n : ℕ) (a : Fin n → Step) :
    wordRead n ⁻¹' {a} ∩ survives n = {w : PeelingSequence | ∀ i : Fin n, w i = some (a i)} := by
  ext w
  constructor
  · rintro ⟨he, hw⟩ i
    have he' := congrFun he i
    have hi := hw i
    cases hx : w i with
    | none => simp [hx] at hi
    | some s => simpa [wordRead, hx] using he'
  · intro hw
    refine ⟨funext fun i => ?_, fun i => ?_⟩
    · simp [wordRead, hw i]
    · simp [hw i]

lemma peelWord_atom (b : SideLengths) (n : ℕ) (a : Fin n → Step) :
    peelWordLaw b n {a} = peelWordMass b (List.ofFn a) := by
  rw [peelWordLaw, Measure.sum_apply _ (measurableSet_singleton _), tsum_eq_single a]
  · simp
  · intro c hc
    simp [hc]

theorem surviving_word_law {b : SideLengths} {μ : Measure PeelingSequence}
    (hμ : IsPeelingSequenceLaw b μ) (n : ℕ) :
    (μ.restrict (survives n)).map (wordRead n) = peelWordLaw b n := by
  have := countable_step
  apply Measure.ext_of_singleton
  intro a
  rw [Measure.map_apply (measurable_wordRead n) (measurableSet_singleton _),
    Measure.restrict_apply ((measurable_wordRead n) (measurableSet_singleton _)),
    read_survives, peelWord_atom]
  exact hμ.2.2 n a

theorem peelWord_finite (h1 : S08.L5_10b) (b : SideLengths) (n : ℕ) :
    IsFiniteMeasure (peelWordLaw b n) := by
  have hs := h1.2.2.1 b
  let := hs.1
  rw [← surviving_word_law hs n]
  infer_instance

theorem peelingPath_finite (h1 : S08.L5_10b) (P : ℝ) (b : SideLengths) (h : ℝ≥0) :
    IsFiniteMeasure (peelingPathLaw P b h) := by
  have := peelWord_finite h1 b ⌊F05.peelingTime P * (h : ℝ)⌋₊
  unfold peelingPathLaw peelingIncrementLaw
  infer_instance

#print axioms surviving_word_law
#print axioms peelingPath_finite
end CriticalFK.P163
