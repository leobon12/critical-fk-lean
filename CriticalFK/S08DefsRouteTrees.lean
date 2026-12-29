import CriticalFK.S08DefsFamilies

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.S08

/-- Every birth reads only earlier complete abstract records. The convergence
condition is checked for almost every continuum history under the law of the
first i families, along every matched discrete history.
It is checked along every subsequence, as the couplings exist along these.
Strict buffered jump selections and independently specified interior labels
supply this condition in applications. -/
def FreshFamilyStarts (k : ℕ) (P : ℕ → ℝ)
    (b : ℕ → ℕ → (ℕ → Fin k → PeelingSequence) → SideLengths)
    (r : ℕ → ℕ → (ℕ → Fin k → PeelingSequence) → Fin k → DiscreteRequest)
    (z : ℕ → (ℕ → Fin k → S07.CornerPath) → ℝ × ℝ)
    (q : ℕ → (ℕ → Fin k → S07.CornerPath) → Fin k → RealRequest) : Prop :=
  (∀ n, PastDependent (b n) ∧ PastDependent (r n)) ∧ PastDependent z ∧ PastDependent q ∧
  (∀ n i, Measurable (b n i) ∧ Measurable (r n i)) ∧
  (∀ i, Measurable (z i) ∧ Measurable (q i)) ∧
  ∀ i, ∀ᵐ v ∂sequentialLaw (fun _ => emptyCorner)
      (fun i v => sameFieldFamilyLaw (z i v) (q i v)) i,
    ∀ ι : ℕ → ℕ, StrictMono ι → ∀ w : ℕ → ℕ → Fin k → PeelingSequence,
    (∀ j < i, FamilyMarked (P ∘ ι) (fun n => b (ι n) j (w n))
      (fun n => r (ι n) j (w n)) (fun n => w n j) (v j)) →
    ConvergingStarts (P ∘ ι) (fun n => b (ι n) i (w n)) (z i v) ∧
    RequestsConverge (P ∘ ι) (fun n => b (ι n) i (w n)) (z i v)
      (fun n => r (ι n) i (w n)) (q i v)

/-- All finite route trees, each fresh node carrying an arbitrary finite
compatible same-source target family. Repeated targets are retained. -/
def FiniteRouteTreeCoupling : Prop :=
  ∀ k P b r z q, FreshFamilyStarts k P b r z q → ∀ depth : ℕ,
    ∃ ι : ℕ → ℕ, StrictMono ι ∧
    ∃ μ : Measure ((ℕ → ℕ → Fin k → PeelingSequence) × (ℕ → Fin k → S07.CornerPath)),
      IsProbabilityMeasure μ ∧
      (∀ n, μ.map (fun x => x.1 n) = sequentialLaw (fun _ _ => none)
        (fun i w => finiteRouteLaw (b (ι n) i w) (r (ι n) i w)) depth) ∧
      μ.map Prod.snd = sequentialLaw (fun _ => emptyCorner)
        (fun i v => sameFieldFamilyLaw (z i v) (q i v)) depth ∧
      ∀ᵐ x ∂μ, ∀ i < depth,
        FamilyMarked (P ∘ ι) (fun n => b (ι n) i (x.1 n))
          (fun n => r (ι n) i (x.1 n)) (fun n => x.1 n i) (x.2 i)

/-- Strict fork transmission is deterministic once matched paths and an
interior label are supplied. No random level may inspect the fresh future.
The path is positive before its lifetime (almost sure under `S07.cornerLaw`, by
`S07.L5_1`): raw increments do not notice an inadmissible step, `forkData` does. -/
def StrictForkTransmission : Prop :=
  ∀ P b w v, (∀ n, 1 < P n) → Tendsto P atTop atTop →
    MarkedPreterminal P b w v →
    (∀ t : ℝ≥0, (t : ℝ≥0∞) < v.1 → v.2.val t ∈ F04.positiveQuadrant) →
    ∀ (a : F14.Side) (h : ℕ → ℕ) (u : ℝ),
      Tendsto (fun n => (h n : ℝ) / P n) atTop (𝓝 u) →
      S07.sidePath v (continuumSide a) 0 > u → 0 < u →
      StrictSwallow v (continuumSide a) u →
      ∃ i : ℕ → ℕ, ∃ c : ℕ → SideLengths, ∃ step : ℕ → F14.Step,
        (∀ᶠ n in atTop, forkData (b n) (w n) a (h n) = some (i n, c n, step n)) ∧
        Tendsto (fun n => stepTime (P n) (i n)) atTop
          (𝓝 ((swallowingTime v (continuumSide a) u).toNNReal : ℝ)) ∧
        Tendsto (fun n => ((c n).left : ℝ) / P n) atTop (𝓝 (forkSplit v a u).1) ∧
        Tendsto (fun n => ((c n).right : ℝ) / P n) atTop (𝓝 (forkSplit v a u).2)

example (P : ℕ → ℝ) (b : ℕ → SideLengths) (r : ℕ → Fin 0 → DiscreteRequest)
    (w : ℕ → Fin 0 → PeelingSequence) (v : Fin 0 → S07.CornerPath) :
    FamilyMarked P b r w v := by intro i; exact i.elim0

end CriticalFK.S08
