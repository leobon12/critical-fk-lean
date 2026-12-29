import CriticalFK.S09DefsPlacements

noncomputable section
open Set Filter Topology
namespace CriticalFK.S09

/-- Raw routed-loop comparison data. Ring matching, shrinking cells, and
capture are assertions of `TourRoutingInput`, not constructor requirements. -/
structure TourRouting (x : ℕ → FiniteSample) (y : SphereSample) where
  tour : ∀ n, SourceLoop (x n) → C(ST3.LoopCircle, Source (x n))
  matchLoop : ∀ n, ST3.Occurrence y.1.2 → Option (SourceLoop (x n))
  cell : ℕ → Set ST3.Sphere
  address : ∀ n, SourceLoop (x n) → ℕ
  error : ℕ → ℝ

/-- Read the same complete source tours through continuous comparison maps
before promotion to homeomorphisms. Source tours remain genuine simple loops.
The metric on their images is the owner's full-tour metric, not Hausdorff. -/
def RawFullLoopComparison (x : ℕ → FiniteSample) (y : SphereSample)
    (G : ∀ n, C(Source (x n), ST3.Sphere)) : Prop :=
  ∃ χ : ∀ n, SourceLoop (x n) → C(ST3.LoopCircle, Source (x n)),
    (∀ n i, Function.Injective (χ n i) ∧ Set.range (χ n i) =
      ST1.interfaceTrace (ST1.representative (x n).2.1).1.val
        (ST1.representative (x n).2.1).2 i) ∧
    ∀ ε > 0, ∀ᶠ n in atTop,
      ∃ (A : Set (SourceLoop (x n))) (B : Set (ST3.Occurrence y.1.2)) (e : A ≃ B),
        (∀ i : A,
          ST3.dLoop (ST3.loopOf ((G n).comp (χ n i.val)))
            (ST3.occurrenceLoop (e i).val) < ε ∧
          |(S03.bluePerimeter (ST1.representative (x n).2.1) i.val : ℝ) /
            S03.B (x n).1 - intrinsicLength y.1.1 (ST3.occurrenceLoop (e i).val)| < ε ∧
          |(S03.redPerimeter (ST1.representative (x n).2.1) i.val : ℝ) /
            S03.B (x n).1 - intrinsicLength y.1.1 (ST3.occurrenceLoop (e i).val)| < ε) ∧
        (∀ i, i ∉ A → (ST3.loopOf ((G n).comp (χ n i))).diameter ≤ ε) ∧
        (∀ j, j ∉ B → (ST3.occurrenceLoop j).diameter ≤ ε)

end CriticalFK.S09
