import CriticalFK.S07DefsEstimates
import CriticalFK.ST3Soup

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.S07

/-- The nonnested CLE law is ST3's intensity-one soup extraction, retained
jointly with the sample of the limit. Positive child loops are distinct occurrences. -/
def PositiveCLE (Q : Measure LimitSample) : Prop :=
  ∃ R : ProbabilityMeasure (LimitSample × ST3.LoopCollection × ST3.LoopCollection),
    (R : Measure (LimitSample × ST3.LoopCollection × ST3.LoopCollection)).map Prod.fst = Q ∧
    ST3.IsPoissonSoupIn (ST3.disk 1) (R.map (fun x => x.2.1)) ∧
    (∀ᵐ x ∂(R : Measure (LimitSample × ST3.LoopCollection × ST3.LoopCollection)),
      ST3.IsOuterBoundaryCollection x.2.1 x.2.2 ∧
      x.2.2.IsSimpleDisjoint ∧
      ∃ f : {n : ℕ // ∃ c, (limitBranch x.1).exploration.offspring n = some c ∧
          c.positive = true} → ST3.Occurrence x.2.2,
      Function.Injective f ∧
      ∀ n c, (limitBranch x.1).exploration.offspring n.val = some c →
        OnePoint.some '' (c.chart '' IGBlueprint.D) = ST3.loopInterior (ST3.occurrenceLoop (f n)) ∧
        JordanJump c)

/-- Localized measure changes converge as finite measures, without dividing
by a survival probability. A.e. continuity is stated directly in J1. -/
def WeightedRawConvergence (γ : ℕ → ℝ) (z : ℕ → ℝ × ℝ) (w : ℝ × ℝ) : Prop :=
  ∀ t : ℝ≥0, ∀ F : RawPath → ℝ, Measurable F → J1Continuous F →
    Bornology.IsBounded (range F) →
    ∀ A : Set RawPath, MeasurableSet A →
    (∀ᵐ v ∂rawCauchyLaw, ∀ vs : ℕ → RawPath, LocalJ1 vs v →
      Tendsto (fun n => if vs n ∈ A then (1 : ℝ) else 0) atTop
        (𝓝 (if v ∈ A then 1 else 0))) →
    (∃ ε M : ℝ, 0 < ε ∧ ε < M ∧ ∀ n v, v ∈ A →
      ∀ s ∈ Icc 0 t, (z n + v.val s).1 ∈ Icc ε M ∧ (z n + v.val s).2 ∈ Icc ε M) →
    Tendsto (fun n => ∫ v in A, F v ∂((S05.stableLaw (γ n)).withDensity
      (S05.hWeight (γ n) (z n) t))) atTop
      (𝓝 (∫ v in A, F v ∂rawCauchyLaw.withDensity (F04.survivingDensity w t)))

def stoppedCadlag (v : CornerPath) (t : ℝ≥0) : RawPath :=
  if h : IsCadlag (F04.stoppedPrefix t v.2.val)
  then ⟨F04.stoppedPrefix t v.2.val, h⟩ else S05.constantLengths 0

def StoppedTest (F : ℝ≥0 × RawPath → ℝ) : Prop :=
  Measurable F ∧ Bornology.IsBounded (range F) ∧
  ∀ t v (tn : ℕ → ℝ≥0) vn, Tendsto tn atTop (𝓝 t) → LocalJ1 vn v →
    Tendsto (fun n => F (tn n, vn n)) atTop (𝓝 (F (t,v)))

/-- All signed size/pre/post boundaries in the retained finite selection are
excluded, not just atoms of jump magnitude. -/
def NullJumpTest (q : JumpTest) (z : ℝ × ℝ) : Prop :=
  AdmissibleTest q ∧ ∀ᵐ v ∂cornerLaw z,
    (∀ j, IsJump v j → j.1 ≤ q.horizon →
      j.1 ≠ q.horizon ∧ |sideJump v j.2 j.1| ≠ q.threshold ∧
      Function.leftLim v.2.val j.1 ∉ frontier q.preSet ∧
      v.2.val j.1 ∉ frontier q.postSet ∧ sideJump v j.2 j.1 ∉ frontier q.sizeSet)

def selectedValue (q : JumpTest) (F : ℝ≥0 × RawPath → ℝ) (v : CornerPath) : ℝ :=
  if selectedStop q v < v.1 then
    F ((selectedStop q v).toNNReal, stoppedCadlag v (selectedStop q v).toNNReal) else 0

def SelectedFiniteConvergence (γ : ℕ → ℝ) (starts : ℕ → ℝ × ℝ) (z : ℝ × ℝ) : Prop :=
  ∀ q, NullJumpTest q z → ∀ F, StoppedTest F →
    Tendsto (fun n => ∫ p, selectedValue q F (branchPath (cutReadout (γ n) p))
      ∂cutSampleLaw (γ n) (starts n)) atTop
      (𝓝 (∫ v, selectedValue q F v ∂cornerLaw z))

/-- Joint extraction keeps countably many fields, measures, maps and ordered
full tours. Lifetime convergence is deliberately absent. -/
def FullExtraction (γ : ℕ → ℝ) (starts : ℕ → ℝ × ℝ) (z : ℝ × ℝ) : Prop :=
  ∃ k : ℕ → ℕ, StrictMono k ∧ ∃ Q : Measure LimitSample,
    Q.map (fun w => branchPath (limitBranch w)) = cornerLaw z ∧
    CoupledLimit (fun n => γ (k n)) (fun n => starts (k n)) Q ∧
    (∀ᵐ w ∂Q, TourConverges (approxBranch (fun n => γ (k n)) w) (limitBranch w))

/-- Records the positive compact tests and their uniform errors separately
from the existence of a coupled extraction. The closed trunk is the
target-completed one (S07DefsEndpoints). -/
def LimitConclusion (γ : ℕ → ℝ) (starts : ℕ → ℝ × ℝ) (z : ℝ × ℝ) : Prop :=
  FullExtraction γ starts z ∧
  ClosureTightness γ starts ∧ SmallChildren γ starts ∧
  TrunkOscillation γ starts ∧ TerminalShrink γ starts z ∧
  ∀ Q, IsGeometricLimit z Q → NoncollapseLaw Q ∧ PositiveCLE Q ∧
    MarkedPastLaw Q limitBranch ∧
    (∀ᵐ w ∂Q, ContinuousOn (completedTrunk (limitBranch w))
      (Icc 0 (limitBranch w).exploration.lifetime.toNNReal) ∧ NoPlateau (limitBranch w))

example (γ starts z) (h : LimitConclusion γ starts z) : FullExtraction γ starts z := h.1

end CriticalFK.S07
