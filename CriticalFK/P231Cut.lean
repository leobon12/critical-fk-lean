import CriticalFK.S11StatementsLengths
import CriticalFK.S07DefsRecursiveLaws

/-! P231: C6.15-future is cut into four named parts. This file has the texts
and the proof that the four parts give the statement; it proves none of the parts.
(1) `CommonCallers`: the callers inside a common internal caller are common.
(2) `CommonCharts`: two copies of an internal caller differ by one automorphism of the disk.
(3) `CallerInputs`: the input of each slot has the law class of a critical input.
(4) `BranchEquivariance`, `TreeEquivariance`: off a null set the exploration does not see
    the chart, for ALL automorphisms at once. -/
noncomputable section
open Set Filter MeasureTheory IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P231
open S11
open S04 (DiskAut autMap)

/-- A rooted disk with a scalar field, and the same seen through an automorphism. The area
is left out: no path, point or length of the exploration reads it. -/
structure Moved (A : DiskAut) (x x' : S05.D × Fld dWin) : Prop where
  field : S05.unitField 2 x'.1.1 = chg 2 dWin (autMap A) (S05.unitField 2 x.1.1)
  boundary : (x.1.1.2.2 : Measure ℂ) = (x'.1.1.2.2 : Measure ℂ).map (autMap A)
  scalar : x'.2 = pullAdd dWin (autMap A) (fun _ => 0) x.2

/-- Two closed-disk charts which differ by the automorphism `A`. -/
def ChartsVia (A : DiskAut) (f g : ℂ → Sph) : Prop :=
  Continuous f ∧ Continuous g ∧ ∀ z ∈ Metric.closedBall (0 : ℂ) 1, g z = f (autMap A z)

/-- (1) A caller of copy s inside a common internal caller, which descends from it or
whose base wall has its disk in U, is a caller of copy r.
Means are integers, hence countably many. from: P6.1, U6.1. -/
def CommonCallers : Prop :=
  ∀ d : DepthReader, IsGraphDepth d → ∀ K U p q P, ComparisonLaw d K U p q P →
    ∀ᵐ b ∂P, (∀ s n, Present d b s n → ∃ k : ℤ, (slotCaller d b s n).node.mean = k) ∧
      ∀ s n r m, Present d b s n → Present d b r m →
        InternalCaller (slotCaller d b s n) (points U) →
        SameCaller (slotCaller d b s n) (slotCaller d b r m) →
        ∀ i, Present d b s i →
          points (slotCaller d b s i).node.domain ⊆ points (slotCaller d b s n).node.domain →
          (Descends (slotCaller d b s n) (slotCaller d b s i) ∨
            closure (onSphere (slotCaller d b s i).root.domain) ⊆ onSphere U) →
          ∃ k, Present d b r k ∧ SameCaller (slotCaller d b s i) (slotCaller d b r k)

/-- (2) from: P6.1 (common field, common constant), L4.5 (lengths in all charts). -/
def CommonCharts : Prop :=
  ∀ d : DepthReader, IsGraphDepth d → ∀ K U p q P, ComparisonLaw d K U p q P →
    ∀ᵐ b ∂P, ∀ s n r m, Present d b s n → Present d b r m →
      InternalCaller (slotCaller d b s n) (points U) →
      SameCaller (slotCaller d b s n) (slotCaller d b r m) →
      ∃ A : DiskAut, ChartsVia A (b.quantum s n).embed (b.quantum r m).embed ∧
        ∀ x x' : ℂ, Moved A (((b.quantum s n).disk, x), unitScalar d b s n)
          (((b.quantum r m).disk, x'), unitScalar d b r m)

/-- (3) What holds on a measurable set of full measure for every critical input holds for
the input of every slot. Measurability is needed: perimeter and split are random.
from: the definitions only. -/
def CallerInputs : Prop :=
  ∀ d K U p q P, ComparisonLaw d K U p q P →
  ∀ Q : Measure ComparisonSample, IsProbabilityMeasure Q → FreshEndpointCoupling P Q →
  ∀ c : ℝ,
    (∀ G : Set (S05.D × Fld dWin), MeasurableSet G →
      (∀ l : ℝ, 0 < l → ∀ᵐ x ∂(S05.K 2 l).prod (gffLaw dWin (fun _ => c)), x ∈ G) →
      ∀ᵐ w ∂Q, ∀ s n, Present d w.1 s n →
        (slotCaller d w.1 s n).node.mean * S10.heightGap = c →
        ((((w.1.quantum s n).disk, (w.2 s n).1), unitScalar d w.1 s n) : S05.D × Fld dWin) ∈ G) ∧
    ∀ G : Set (S05.MarkedD × Fld dWin), MeasurableSet G →
      (∀ z ∈ F04.positiveQuadrant, ∀ᵐ x ∂S07.signedInputLaw z c, x ∈ G) →
      ∀ᵐ w ∂Q, ∀ s n j, Present d w.1 s n →
        (slotCaller d w.1 s n).node.mean * S10.heightGap = c →
        (((((w.1.quantum s n).disk, (w.2 s n).1), (w.2 s n).2 j), unitScalar d w.1 s n) :
          S05.MarkedD × Fld dWin) ∈ G

/-- (4a) One branch. from: P5.7a with the sign tied to the side, P5.3. -/
def BranchEquivariance : Prop :=
  ∀ c : ℝ, ∃ G : Set (S05.MarkedD × Fld dWin), MeasurableSet G ∧
    (∀ z ∈ F04.positiveQuadrant, ∀ᵐ x ∂S07.signedInputLaw z c, x ∈ G) ∧
    (∀ x ∈ G, ‖x.1.1.2‖ ≤ 1 ∧ ‖x.1.2‖ ≤ 1) ∧
    ∀ x ∈ G, ∀ x' ∈ G, ∀ A : DiskAut, Moved A (x.1.1, x.2) (x'.1.1, x'.2) →
      autMap A x'.1.1.2 = x.1.1.2 → autMap A x'.1.2 = x.1.2 →
      ∀ f g, ChartsVia A f g →
        SameFullBranch (S07.branchInField x.1 c x.2) (S07.branchInField x'.1 c x'.2) f g

/-- (4b) The whole tree. from: P5.7, (4a). -/
def TreeEquivariance : Prop :=
  ∀ c : ℝ, ∃ G : Set (S05.D × Fld dWin), MeasurableSet G ∧
    (∀ l : ℝ, 0 < l → ∀ᵐ x ∂(S05.K 2 l).prod (gffLaw dWin (fun _ => c)), x ∈ G) ∧
    (∀ x ∈ G, ‖x.1.2‖ ≤ 1) ∧
    ∀ x ∈ G, ∀ x' ∈ G, ∀ A : DiskAut, Moved A x x' →
      autMap A x'.1.2 = x.1.2 → ∀ f g, ChartsVia A f g →
      ∀ᵐ u ∂S07.freshTreeUniforms, ∀ a,
        (jumpStates x.1 c x.2 u a).map (unchartedLaunch f) =
          (jumpStates x'.1 c x'.2 u a).map (unchartedLaunch g)

end CriticalFK.P231
