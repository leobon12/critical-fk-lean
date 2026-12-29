import CriticalFK.S07DefsRecursiveLaws
import CriticalFK.S07DefsPower

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.S07

/-- L5.8a, p.65: the generator plus negative-child cost is split-independent
and strictly negative for powers just below two. Repair: explicitly 1<p<2;
the negative small-jump cost diverges for p≤1. Symmetric PV, factor 1/2.
from: L5_1, L5_1a, X-Levy; endpoint differentiation and scaling. -/
def L5_8a : Prop :=
  contractionDrift 2 = 1 ∧ ∃ p₀ : ℝ, 1 < p₀ ∧ p₀ < 2 ∧
    ∀ p : ℝ, p₀ < p → p ≤ 2 → 0 < contractionDrift p ∧
      (∀ x : ℝ, 0 < x → x < 1 →
        Tendsto (fun q : ℝ × ℝ => splitPowerCost p x q.1 q.2)
          ((𝓝[>] (0 : ℝ)) ×ˢ atTop) (𝓝 (-2 * contractionDrift p))) ∧
      (∀ x y : ℝ, 0 < x → 0 < y →
        Tendsto (fun q : ℝ × ℝ => generalPowerTruncation p x y q.1 q.2)
          ((𝓝[>] (0 : ℝ)) ×ˢ atTop)
          (𝓝 (-contractionDrift p * Real.rpow (x + y) (p - 1))))

/-- Global measurable enumeration of ST3 loop occurrences, retaining multiplicity.
from: standard-Borel measurable enumeration; required for the actual tiling map. -/
def LoopEnumeration_exists : Prop := IsLoopEnumerator loopEnumerator

/-- Exact branching moment estimates, retaining infinity in all sums. The generation
sums are integrated over the coupling, for the tiling read from the sample. -/
def OffspringBounds (p : ℝ) : Prop :=
  0 < betaCost p ∧ negativeMean p < 1 ∧ positiveMean p < ⊤ ∧
  (∀ z ∈ F04.positiveQuadrant,
    (∫⁻ v, integratedPower p v ∂cornerLaw z) < ⊤ ∧
    (∫⁻ v, offspringPower false p v ∂cornerLaw z) +
      ENNReal.ofReal (contractionDrift p) * (∫⁻ v, integratedPower p v ∂cornerLaw z) ≤
        ENNReal.ofReal (Real.rpow (z.1 + z.2) p) ∧
    (∫⁻ v, offspringPower true p v ∂cornerLaw z) =
      ENNReal.ofReal (betaCost p) * (∫⁻ v, integratedPower p v ∂cornerLaw z)) ∧
  (∀ s : ℝ, 0 < s →
    (∫⁻ v, offspringPower false p v ∂uniformSplitLaw s) =
      negativeMean p * ENNReal.ofReal (Real.rpow s p) ∧
    (∫⁻ v, offspringPower true p v ∂uniformSplitLaw s) =
      positiveMean p * ENNReal.ofReal (Real.rpow s p)) ∧
  ∀ s c : ℝ, 0 < s → ∀ n : ℕ,
    (∫⁻ w, generationPower (recursiveTiling c w) p n ∂recursiveCoupling s c) ≤
      negativeMean p ^ n * ENNReal.ofReal (Real.rpow s p)

/-- L5.8b, pp.65–66: fresh UNIFORM splitting gives strict negative-generation
contraction and finite positive-offspring power sums, with the exact beta cost.
No uniform contraction over deterministic splits is asserted.
from: L5_1, L5_6c, P5_7, L5_8a, X-Levy compensation and scaling. -/
def L5_8b : Prop := ∀ p : ℝ, 1 < p → p < 2 → 0 < contractionDrift p → OffspringBounds p

/-- General countably branching tree lemma: first make the large-diameter
subtree finitely branching, then apply the infinite-ray argument.
from: deterministic tree compactness; used in L5_8c. -/
def NullTree_finite : Prop := ∀ C : Node → Set ℂ, NestedNullTree C →
  ∀ ε > 0, {v | ENNReal.ofReal ε ≤ Metric.ediam (C v)}.Finite

/-- L5.8c, p.66: shrinking siblings and both kinds of infinite rays give
uniform mesh in the ancestor chart and discovery of EVERY positive-diameter
nested CLE loop. Closed-disk, not merely open-disk, local finiteness is needed.
from: L4.9, P4.10, E4.1, L5_4b, L5_5, P5_7, P5_7b, L5_8b, X-SW-Soup,
LoopEnumeration_exists. -/
def L5_8c : Prop := ∀ s c : ℝ, 0 < s →
  ∀ᵐ w ∂recursiveCoupling s c, ShrinkingTiling (recursiveTiling c w)

/-- General measure lemma, keeping the same actual measure on all components.
from: countable additivity, not a quantum-area reconstruction theorem. -/
def Area_from_nullSkeleton : Prop :=
  ∀ μ : Measure ℂ, ∀ U : Set ℂ, ∀ V : ℕ → Set ℂ,
    MeasurableSet U → (∀ n, MeasurableSet (V n)) →
    (∀ n, V n ⊆ U) → Pairwise (fun i j => Disjoint (V i) (V j)) →
    μ (U \ ⋃ n, V n) = 0 →
    μ.restrict U = Measure.sum (fun n => μ.restrict (V n))

/-- L5.8d, p.66: the actual critical area annihilates the entire skeleton and
adds over jump interiors, simultaneously at every node. Repair: use the
special independent-Lebesgue-null-set property, not diffuseness alone.
from: L2.2, L2.7, L2.8, L4.4, L5_5, P5_7, P5_7b, X-MSW-CPI, X-SSW-Radii. -/
def L5_8d : Prop := ∀ s c : ℝ, 0 < s →
  ∀ᵐ w ∂recursiveCoupling s c, ExactAreaTiling (recursiveTiling c w)

/-- L5.8, pp.65–66: the actual same-field recursive cutting is a complete
shrinking tiling with exact area sums and one uniform-split contraction power.
from: P5_3, P5_7, P5_7b, L5_8a, L5_8b, L5_8c, L5_8d. -/
def L5_8 : Prop := ∃ p : ℝ, 1 < p ∧ p < 2 ∧ OffspringBounds p ∧
  ∀ s c : ℝ, 0 < s → IsProbabilityMeasure (tilingLaw s c) ∧
    ∀ᵐ w ∂recursiveCoupling s c,
      ShrinkingTiling (recursiveTiling c w) ∧ ExactAreaTiling (recursiveTiling c w)

/-- Measurability and total-mass check for the actual recursion/readout. Measurability is
almost everywhere for the law of the input.
from: P5_7, measurable selected charts/labels, countable product construction,
LoopEnumeration_exists. -/
def RecursiveReadout_measurable : Prop :=
  (∀ s c : ℝ, 0 < s → AEMeasurable (recursiveTiling c) (recursiveCoupling s c)) ∧
  (∀ s c : ℝ, 0 < s → IsProbabilityMeasure (tilingLaw s c))

theorem L5_8_of (ha : L5_8a) (hb : L5_8b) (hc : L5_8c) (hd : L5_8d)
    (hm : RecursiveReadout_measurable) : L5_8 := by
  obtain ⟨p₀, hlow, hhigh, hdrift⟩ := ha.2
  let p := (p₀ + 2) / 2
  have hp₀ : p₀ < p := by dsimp [p]; linarith
  have hp1 : 1 < p := lt_trans hlow hp₀
  have hp2 : p < 2 := by dsimp [p]; linarith
  refine ⟨p, hp1, hp2, hb p hp1 hp2 (hdrift p hp₀ hp2.le).1, ?_⟩
  intro s c hs
  exact ⟨hm.2 s c hs, (hc s c hs).and (hd s c hs)⟩

end CriticalFK.S07
