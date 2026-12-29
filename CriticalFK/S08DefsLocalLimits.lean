import CriticalFK.S08DefsConvergence
import CriticalFK.S07DefsCanonical

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.S08

instance : MeasurableSpace SideLengths := ⊤
instance : DiscreteMeasurableSpace SideLengths := ⟨fun _ => trivial⟩

def stopVector (h : ℝ≥0) (p : VectorPath) : VectorPath :=
  if H : ∃ q : VectorPath, ∀ t, q t = p (min t h) then H.choose
  else GMCTilings.stepPath 1 (fun _ => 0)

def translateVector (z : ℝ × ℝ) (p : VectorPath) : VectorPath :=
  if H : ∃ q : VectorPath, ∀ t, vectorEval q t = z + vectorEval p t then H.choose
  else GMCTilings.stepPath 1 (fun _ => 0)

def rawLimitLaw (z : ℝ × ℝ) : Measure VectorPath := rawVectorLaw.map (translateVector z)

def cornerPrefixLaw (z : ℝ × ℝ) (h : ℝ≥0) : Measure VectorPath :=
  ((S07.cornerLaw z).restrict {v | (h : ℝ≥0∞) < v.1}).map
    (fun v => stopVector h (vectorVersion v.2))

/-- The killed prefix law is a finite subprobability measure, not a
conditional probability on survival. -/
def LocalizedLengthConvergence : Prop :=
  ∀ P b z, ConvergingStarts P b z → ∀ h δ M A,
    SurvivalTest (cornerPrefixLaw z h) h δ M A →
    S03.WeakLimit (fun n => (peelingPathLaw (P n) (b n) h).restrict A)
      ((cornerPrefixLaw z h).restrict A)

/-- An iterated kernel is evaluated only on previous observations. The list
of fresh experiments can include children selected from ancestor records. -/
def sequentialLaw {E : Type} [MeasurableSpace E] (e : E)
    (K : ℕ → (ℕ → E) → Measure E) : ℕ → Measure (ℕ → E)
  | 0 => Measure.dirac (fun _ => e)
  | n + 1 => (sequentialLaw e K n).bind
      (fun x => (K n x).map (fun y => Function.update x n y))

def PastDependent {E B : Type} (f : ℕ → (ℕ → E) → B) : Prop :=
  ∀ i x y, (∀ j < i, x j = y j) → f i x = f i y

def emptyCorner : S07.CornerPath :=
  (0, ⟨fun _ => (0, 0), continuous_const.isCadlag⟩)

/-- Positive starting kernels are supplied by the actual parent jump/target
observation. Continuity is required along jointly matched parent records,
which excludes arbitrary discontinuous jump selections and zero side splits.
It is required for almost every continuum history under the law of the first i
kernels. For ALL histories only constant
starts qualified: a history of lifetime zero is matched by every sequence.
It is required along every subsequence ι: the couplings below exist along
subsequences only, and their histories are matched along ι, not for all n. -/
def FreshStarts (P : ℕ → ℝ)
    (b : ℕ → ℕ → (ℕ → PeelingSequence) → SideLengths)
    (z : ℕ → (ℕ → S07.CornerPath) → ℝ × ℝ) : Prop :=
  (∀ n, PastDependent (b n)) ∧ PastDependent z ∧
  (∀ n i, Measurable (b n i)) ∧ (∀ i, Measurable (z i)) ∧
  ∀ i, ∀ᵐ v ∂sequentialLaw emptyCorner (fun i v => S07.cornerLaw (z i v)) i,
    ∀ ι : ℕ → ℕ, StrictMono ι → ∀ w : ℕ → ℕ → PeelingSequence,
    (∀ j < i, MarkedPreterminal (P ∘ ι) (fun n => b (ι n) j (w n)) (fun n => w n j) (v j)) →
    ConvergingStarts (P ∘ ι) (fun n => b (ι n) i (w n)) (z i v)

/-- General finite fresh-kernel iteration. Every finite joint marginal has
its exact law. This predicate has no claim about terminal durations. -/
def FreshFiniteCoupling : Prop :=
  ∀ P b z, FreshStarts P b z → ∀ k : ℕ,
    ∃ ι : ℕ → ℕ, StrictMono ι ∧
    ∃ μ : Measure ((ℕ → ℕ → PeelingSequence) × (ℕ → S07.CornerPath)),
      IsProbabilityMeasure μ ∧
      (∀ n, μ.map (fun x => x.1 n) = sequentialLaw (fun _ => none)
        (fun i w => peelingSequenceLaw (b (ι n) i w)) k) ∧
      μ.map Prod.snd = sequentialLaw emptyCorner (fun i v => S07.cornerLaw (z i v)) k ∧
      ∀ᵐ x ∂μ, ∀ i < k,
        MarkedPreterminal (P ∘ ι) (fun n => b (ι n) i (x.1 n))
          (fun n => x.1 n i) (x.2 i)

example : emptyCorner.1 = 0 := rfl
example {E : Type} [MeasurableSpace E] (e : E) (K : ℕ → (ℕ → E) → Measure E) :
    sequentialLaw e K 0 = Measure.dirac (fun _ => e) := rfl

end CriticalFK.S08
