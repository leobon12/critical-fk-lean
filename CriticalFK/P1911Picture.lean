import CriticalFK.P1911Defs
import CriticalFK.P1911Finite
import CriticalFK.P705Blue
import CriticalFK.P1836Weights

/-! P1911: **the finite maps near one sphere**, seen in a chart in which the sampled point is at ∞, and the unit of the Palm weights. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1911
open ST3 (Loop LoopCollection Occurrence occurrenceLoop ParametrizedLoop loopOf)
open S08 S09 I01 P539

/-- The maps z j, placed by H j, converge to the marked sphere S with all large loops, their lengths and the areas; S is typical; the blue side of the
marked loop of z j becomes the bounded side of the marked loop of S. The marks of S are not used. -/
structure Picture (ℓ : ST2.State × Loop → ℝ) (z : ℕ → PalmSample) (S : SphereMarked) (H : ∀ j, Source (markOf (z j)).1 ≃ₜ ST3.Sphere) : Prop where
  size : Tendsto (fun j => (z j).1) atTop atTop
  disjoint : S.1.1.2.IsSimpleDisjoint
  plane : ∀ i : Occurrence S.1.1.2, (OnePoint.infty : ST3.Sphere) ∉ (occurrenceLoop i).trace
  null : ∀ i : Occurrence S.1.1.2, (S.1.1.1.2 : Measure ST3.Sphere) (occurrenceLoop i).trace = 0
  atoms : ∀ q : ST3.Sphere, (S.1.1.1.2 : Measure ST3.Sphere) {q} = 0
  sides : ∀ (i : Occurrence S.1.1.2) b, 0 < (S.1.1.1.2 : Measure ST3.Sphere) (sideDomain (occurrenceLoop i) b)
  length : ∀ i : Occurrence S.1.1.2, 0 < ℓ (S.1.1.1, occurrenceLoop i) ∧
    ℓ (S.1.1.1, occurrenceLoop i) = intrinsicLength S.1.1.1 (occurrenceLoop i)
  marked : ∃ i : Occurrence S.1.1.2, occurrenceLoop i = S.2.1
  area : FiniteWeakly (fun j => placedArea (markOf (z j)).1 (H j)) (S.1.1.1.2 : Measure ST3.Sphere)
  loops : FullLoopComparison (fun j => (markOf (z j)).1) S.1 H
  central : ∃ η : ℕ → ParametrizedLoop, (∀ j, P1828.Tours (z j) (H j) (markedLoop (z j)).loop (η j)) ∧
    Tendsto (fun j => loopOf (η j)) atTop (𝓝 S.2.1) ∧
    ∀ᶠ j in atTop, H j '' S03.blueSide (P1828.Map (z j)) (markedLoop (z j)).loop = sideDomain (loopOf (η j)) false

/-- The unit of the Palm weights of the maps with k+1 edges: the weight of a loop of length s is about s^5 exp(-s-1/s) units. -/
def unitWeight (k : ℕ) : ℝ≥0∞ := ENNReal.ofReal (P1836.common (unitScale k) k)

/-- The Palm weights of all flags of one loop. -/
def loopSum (k : ℕ) (P : ℝ) (c : ST1.F (ST4.size k)) (L : ST1.Interface (ST1.representative c).1.val (ST1.representative c).2) : ℝ≥0∞ :=
  ∑ d, if loopAt (ST1.representative c) d = L then flagWeight P k c d else 0

/-- s^5 exp(-s-1/s). -/
def lengthWeight (s : ℝ) : ℝ≥0∞ := ENNReal.ofReal (P1816.shape.weight s)

/-- The frame p of S as a new sphere: p goes to 0, 1, ∞. -/
def moved (S : SphereMarked) (p : Fin 3 → ST3.Sphere) : SphereMarked := H23.markedOf (P623.movedPalm (H23.palmOf S) p) p

/-- The placement followed by the change of frame. -/
def movedPlace {E : Type} [TopologicalSpace E] (H : E ≃ₜ ST3.Sphere) (p : Fin 3 → ST3.Sphere) : E ≃ₜ ST3.Sphere :=
  H.trans (ST2.normalizingMap p).symm

end CriticalFK.P1911
