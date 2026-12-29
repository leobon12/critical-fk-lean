import CriticalFK.S08StatementsPeeling
import CriticalFK.S08DefsConvergence
import Mathlib.Probability.Independence.InfinitePi

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P162
open S08

/-- The third clause of E5.1 supplies precisely the normalization needed. -/
lemma rawMove_probability (h : S08.E5_1) :
    IsProbabilityMeasure (rawMoveLaw S03.cStar S03.f S03.gTilde) := by
  constructor
  simpa [rawMoveLaw, Measure.sum_apply _ MeasurableSet.univ] using h.2.2.1

lemma rawSequence_exists (h : S08.E5_1) :
    ∃ μ : Measure RawSequence, IsProbabilityMeasure μ ∧
      ∀ n, μ.map (fun w (i : Fin n) => w i) = rawWordLaw S03.cStar S03.f S03.gTilde n := by
  let _ := rawMove_probability h
  refine ⟨Measure.infinitePi (fun _ : ℕ => rawMoveLaw S03.cStar S03.f S03.gTilde),
    inferInstance, ?_⟩
  intro n
  rw [Measure.map_infinitePi_infinitePi_of_inj
    (f := fun i : Fin n => i.val) Fin.val_injective, Measure.infinitePi_eq_pi]
  rfl

lemma rawSequence_spec (h : S08.E5_1) :
    IsProbabilityMeasure rawSequenceLaw ∧
      ∀ n, rawSequenceLaw.map (fun w (i : Fin n) => w i) =
        rawWordLaw S03.cStar S03.f S03.gTilde n := by
  have H := rawSequence_exists h
  simpa only [rawSequenceLaw, dite_eq_left H] using H.choose_spec

end CriticalFK.P162
