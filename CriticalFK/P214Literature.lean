import CriticalFK.S10StatementsFans

/-! The local-set input of P214, as a named closed proposition.

Source: Aru--Sepulveda--Werner, arXiv:1603.03362v3, Section 6.1, pp. 18--20
(especially Remark 19), and Proposition 20 with its proof, p. 22.

It is PROVED: `P214.pairedSurvival_of` in `P214Main.lean`, from U6.1a alone.
The proof of U6.2f (`P214Survive.lean`) does not use this file. -/
noncomputable section
open MeasureTheory Set IGBlueprint
open scoped ENNReal
namespace CriticalFK.P214
open S10

/-- The precise measurable paired-survival input. No area expectation or
geometric mesh conclusion is included. -/
def PairedSurvival : Prop := ∀ U : Window, IsJordanWindow U → ∀ c : ℝ,
  (∀ n : ℕ, MeasurableSet {x : Fld U × ℂ | x.2 ∈ activeAreaSet U c x.1 n}) ∧
  ∀ z ∈ points U, ∀ k : ℕ,
    (gffLaw U (fun _ => c * heightGap)) {h | z ∈ activeAreaSet U c h (2 * k)} =
      (1 / 2 : ℝ≥0∞) ^ k

end CriticalFK.P214
