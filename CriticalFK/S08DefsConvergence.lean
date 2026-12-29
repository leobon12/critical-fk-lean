import CriticalFK.S08DefsPeeling
import CriticalFK.S07DefsDriver

/-! Local path and marked-jump convergence. No convergence of terminal
lifetimes is hidden in the topology. Countable observations use one joint law
and its finite projections; target policies have no fresh-filling argument. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.S08
open F14

abbrev RawSequence := ℕ → RawMove
abbrev PeelingSequence := ℕ → Option Step

def rawSequenceLaw : Measure RawSequence :=
  if H : ∃ μ : Measure RawSequence, IsProbabilityMeasure μ ∧
    ∀ n, μ.map (fun w (i : Fin n) => w i) = rawWordLaw S03.cStar S03.f S03.gTilde n
  then H.choose else 0

def rawSequencePath (P : ℝ) (z : ℝ × ℝ) (w : RawSequence) : VectorPath :=
  GMCTilings.stepPath (Real.toNNReal (1 / F05.peelingTime P)) fun j =>
    let v : ℝ × ℝ := ∑ i ∈ Finset.range j, rawVector (w i)
    WithLp.toLp 2 ![z.1 + v.1 / P, z.2 + v.2 / P]

/-- Finite survival cylinders, plus an absorbing absent step. These determine
all stopped cylinders by differences; no survival renormalization occurs. -/
def IsPeelingSequenceLaw (b : SideLengths) (μ : Measure PeelingSequence) : Prop :=
  IsProbabilityMeasure μ ∧
  (∀ᵐ w ∂μ, ∀ i j : ℕ, i ≤ j → w i = none → w j = none) ∧
  ∀ n (a : Fin n → Step), μ {w | ∀ i : Fin n, w i = some (a i)} =
    peelWordMass b (List.ofFn a)

def peelingSequenceLaw (b : SideLengths) : Measure PeelingSequence :=
  if H : ∃ μ, IsPeelingSequenceLaw b μ then H.choose else 0

def sequenceMove (w : PeelingSequence) (i : ℕ) : RawMove :=
  match w i with | none => (.left, 0) | some a => forgetStep a

def sequencePath (P : ℝ) (b : SideLengths) (w : PeelingSequence) : VectorPath :=
  rawSequencePath P ((b.left : ℝ) / P, (b.right : ℝ) / P) (sequenceMove w)

def stepTime (P : ℝ) (i : ℕ) : ℝ := (i + 1) / F05.peelingTime P

def beforeLengths (b : SideLengths) (w : PeelingSequence) (i : ℕ) : Option SideLengths :=
  (List.ofFn (fun j : Fin i => w j)).foldl
    (fun c a => c.bind (fun d => a.bind (lengthStep d))) (some b)

def continuumSide : Side → S07.Side | .left => .left | .right => .right

def PreterminalJ1 (X : ℕ → VectorPath) (v : S07.CornerPath) : Prop :=
  ∀ h : ℝ≥0, (h : ℝ≥0∞) < v.1 → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n in atTop, ∃ l : ℝ≥0 ≃o ℝ≥0,
      (∀ t ≤ h, |(l t : ℝ) - t| < ε) ∧
      ∀ t ≤ h, dist (vectorEval (X n) (l t)) (v.2.val t) < ε

/-- Ordered aperture endpoints and all cyclic inner/outer label positions.
For a bridge the two lost slots are retained explicitly, not identified. -/
def JumpMatch (P : ℕ → ℝ) (b : ℕ → SideLengths) (w : ℕ → PeelingSequence)
    (v : S07.CornerPath) (t : ℝ≥0) (side : Side) : Prop :=
  ∃ i : ℕ → ℕ, ∃ a : ℕ → Step, ∃ before : ℕ → SideLengths,
    (∀ᶠ n in atTop, w n (i n) = some (a n) ∧ beforeLengths (b n) (w n) (i n) =
      some (before n) ∧ (a n).side = side ∧
      SignType.sign ((a n).increment : ℝ) = SignType.sign (S07.sideJump v (continuumSide side) t)) ∧
    Tendsto (fun n => stepTime (P n) (i n)) atTop (𝓝 (t : ℝ)) ∧
    Tendsto (fun n => ((a n).increment : ℝ) / P n) atTop
      (𝓝 (S07.sideJump v (continuumSide side) t)) ∧
    Tendsto (fun n => ((a n).child : ℝ) / P n) atTop
      (𝓝 |S07.sideJump v (continuumSide side) t|) ∧
    Tendsto (fun n => ((before n).get side : ℝ) / P n) atTop
      (𝓝 (S07.sideLeft v (continuumSide side) t)) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      match a n with
      | .bridge _ _ => True
      | .face _ runs => ¬ RingDiscrepancy runs ε)

def MarkedPreterminal (P : ℕ → ℝ) (b : ℕ → SideLengths)
    (w : ℕ → PeelingSequence) (v : S07.CornerPath) : Prop :=
  PreterminalJ1 (fun n => sequencePath (P n) (b n) (w n)) v ∧
  ∀ t side, S07.IsJump v (t, continuumSide side) → JumpMatch P b w v t side

/-- A SINGLE probability measure supplies exact discrete marginals and the
actual S07 corner law. This is stronger than separate finite-test couplings. -/
def LocalCoupling (P : ℕ → ℝ) (b : ℕ → SideLengths) (z : ℝ × ℝ) : Prop :=
  ∃ ι : ℕ → ℕ, StrictMono ι ∧
    ∃ μ : Measure ((ℕ → PeelingSequence) × S07.CornerPath), IsProbabilityMeasure μ ∧
      (∀ n, μ.map (fun x => x.1 n) = peelingSequenceLaw (b (ι n))) ∧
      μ.map Prod.snd = S07.cornerLaw z ∧
      ∀ᵐ x ∂μ, MarkedPreterminal (P ∘ ι) (b ∘ ι) x.1 x.2

/-- First strict crossing, infinity if there is none. Left-limit hits are
excluded by the theorem, rather than silently removed from this infimum. -/
def swallowingTime (v : S07.CornerPath) (a : S07.Side) (u : ℝ) : ℝ≥0∞ :=
  ⨅ t : {t : ℝ≥0 // (t : ℝ≥0∞) < v.1 ∧ S07.sidePath v a t < u}, (t.val : ℝ≥0∞)

def StrictSwallow (v : S07.CornerPath) (a : S07.Side) (u : ℝ) : Prop :=
  let τ := swallowingTime v a u
  τ < v.1 ∧ 0 < τ ∧
  u < S07.sideLeft v a τ.toNNReal ∧ S07.sidePath v a τ.toNNReal < u ∧
  ∀ h : ℝ≥0, (h : ℝ≥0∞) < τ → ∃ ε > (0 : ℝ),
    ∀ t ≤ h, u + ε ≤ S07.sidePath v a t ∧
      (0 < t → u + ε ≤ S07.sideLeft v a t)

/-- Birth observations are lengths, relative roots and already exposed
ancestral labels. They contain no field or future word of the fresh disk. -/
structure BirthData where
  split : ℝ × ℝ
  rootPhase : ℝ
  pinchSource : Bool
  ancestralLabels : List ℝ

instance : MeasurableSpace BirthData := MeasurableSpace.comap
  (fun b => (b.split, b.rootPhase, b.pinchSource, b.ancestralLabels.length, fun i : ℕ => b.ancestralLabels[i]?.getD 0)) inferInstance

/-- Fresh independent uniform randomness is the second argument. Repeated
labels are allowed and designate the same route, not an extra macroscopic fork. -/
structure TargetPolicy (n : ℕ) where
  choose : BirthData → ℝ → Fin n → (Side × ℝ)

def TargetPolicy.Nonanticipating {n : ℕ} (p : TargetPolicy n) : Prop :=
  Measurable (fun x : BirthData × ℝ => p.choose x.1 x.2) ∧
  ∀ b u i, 0 < b.split.1 → 0 < b.split.2 → u ∈ Ico (0 : ℝ) 1 →
    0 < (p.choose b u i).2 ∧ (p.choose b u i).2 <
      (match (p.choose b u i).1 with | .left => b.split.1 | .right => b.split.2)

/-- Finite trees are ordered by birth; children always have a smaller parent
index. The root is index zero. A common source has ONE shared orientation map. -/
structure RouteTree (n : ℕ) where
  parent : Fin n → Option (Fin n)
  selectedJump : Fin n → ℕ
  targets : Fin n → ℕ
  policy : ∀ i, TargetPolicy (targets i)

def RouteTree.Compatible {n : ℕ} (T : RouteTree n) : Prop :=
  (∀ i j, T.parent i = some j → j.val < i.val) ∧
  (∀ i, T.parent i = none ↔ i.val = 0) ∧
  ∀ i, (T.policy i).Nonanticipating

/-- Product sigma algebra on all routes, not independent sampling. -/
abbrev RouteObservations := ℕ → S07.CornerPath

def ProjectiveLaw (μ : ℕ → Measure RouteObservations) (ν : Measure RouteObservations) : Prop :=
  IsProbabilityMeasure ν ∧ ∀ k, ∀ A : Set (Fin k → S07.CornerPath), MeasurableSet A →
    ν {x | (fun i : Fin k => x i) ∈ A} = μ k {x | (fun i : Fin k => x i) ∈ A}

example : beforeLengths ⟨2, 3⟩ (fun _ => none) 0 = some ⟨2, 3⟩ := rfl
example : continuumSide .left = S07.Side.left := rfl
example (b : SideLengths) (H : ¬ ∃ μ, IsPeelingSequenceLaw b μ) :
    peelingSequenceLaw b = 0 := by simp [peelingSequenceLaw, H]
example : Nonempty BirthData := ⟨⟨(1, 1), 0, false, []⟩⟩
example : Nonempty (RouteTree 0) := ⟨⟨Fin.elim0, Fin.elim0, Fin.elim0, fun i => i.elim0⟩⟩

end CriticalFK.S08
