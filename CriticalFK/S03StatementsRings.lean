import CriticalFK.S03DefsGluing
import CriticalFK.S03StatementsVolume

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology ENNReal Classical
namespace CriticalFK.S03

/-- U3.ring, p.33. Exact occurrence cut, scalar counting identity and the full
inserted-test identity with independent fillings and a uniform rooted word.
All factors are explicit in ringPrefactor; negative residual volume is empty.
The deterministic cut has a prescribed link and orientation, so periodic words
are not divided by a purported free cyclic action. from: U3_tutte, U3_disk,
U3_fresh, U3_units. -/
def U3_ring : Prop :=
  (∀ (n : ℕ+) (m : MarkedLoop n), m.start.2 = false →
    let k := bluePerimeter (ST1.representative m.map) m.loop
    let l := redPerimeter (ST1.representative m.map) m.loop
    ∃! q : RingWord k l × (Disk k × Disk l), IsRingCut m q.1 q.2.1 q.2.2) ∧
  (∀ (n : ℕ+) (k l : ℕ), 0 < k+l →
    (∫ M, (loopTypeCount k l M : ℝ) ∂ST1.FiniteModel.finiteModelMeasure n) =
      expectedRingCount n k l) ∧
  (∀ (n : ℕ+) (k l : ℕ), 0 < k+l →
    ∀ test : RingWord k l × (Disk k × Disk l) → ℝ,
    (∃ C : ℝ, ∀ q, |test q| ≤ C) →
    (∫ M, testedLoop k l test M ∂ST1.FiniteModel.finiteModelMeasure n) =
      ringPrefactor n k l * ∫ q,
        (if q.2 ∈ volumeConstraint n k l then test q else 0) ∂ringFillings k l) ∧
  (∀ k l : ℕ, IsProbabilityMeasure (ringWordLaw k l) ∧
    IsProbabilityMeasure (independentDisks k l) ∧ IsProbabilityMeasure (ringFillings k l))

/-- U3.areaError, p.33. The blue filling is contained in the whole blue side,
and only ring triangles can add area. Nested components are retained by the
single-loop complement definition. The start flag has bit false, as in the first
clause of U3_ring: otherwise the cut can be read with the two colours exchanged. from: U3_tutte, U3_ring, U3_units. -/
def U3_areaError : Prop :=
  (∀ (n : ℕ+) (m : MarkedLoop n) (k l : ℕ) (w : RingWord k l)
      (D : Disk k) (E : Disk l), m.start.2 = false → IsRingCut m w D E →
    0 ≤ blueArea (ST1.representative m.map) m.loop - diskVolume D/(2*(n:ℝ)) ∧
    blueArea (ST1.representative m.map) m.loop - diskVolume D/(2*(n:ℝ)) ≤
      (k+l:ℕ)/(2*(n:ℝ))) ∧
  (∀ (n : ℕ+) (M : ST1.Decorated n) (L : ST1.Interface M.1.val M.2),
    MeasurableSet (blueSide M L) ∧ 0 ≤ blueArea M L ∧ blueArea M L ≤ 1 ∧
    ST1.area M.1.val (ST1.interfaceTrace M.1.val M.2 L) = 0) ∧
  (∀ C eps : ℝ, 0 < C → 0 < eps → ∃ N : ℕ,
    ∀ (n : ℕ+) (m : MarkedLoop n) (k l : ℕ) (w : RingWord k l)
      (D : Disk k) (E : Disk l), N ≤ n → (k+l:ℕ) ≤ C*B n → m.start.2 = false →
      IsRingCut m w D E →
    |blueArea (ST1.representative m.map) m.loop-diskVolume D/(2*(n:ℝ))| ≤ eps)

/-- U3.ringConcentration, p.33. Kernel mass TWO, the k+1 geometric-summand
law, moderate-deviation tails, and negligible TOTAL discarded counting mass.
Repair G6: no conditional concentration at each possible exact volume split.
from: U3_ring, U3_criticalDisk, E3_1a for the final tail normalization. -/
def U3_ringConcentration : Prop :=
  (∀ k : ℕ, HasSum (ringKernel k) 2) ∧
  (∀ k l : ℕ, ENNReal.ofReal (ringKernel k l/2) =
    ∑' u : Fin (k+1) → ℕ, if (∑ i, u i) = l then ∏ i, geometricMass (u i) else 0) ∧
  (∃ c C : ℝ, ∃ K : ℕ, 0 < c ∧ 0 < C ∧ ∀ k : ℕ, K ≤ k →
    (∑' l : ℕ, if ¬centralWindow k l then ENNReal.ofReal (ringKernel k l) else 0) ≤
      ENNReal.ofReal (C*exp (-c*sqrt k))) ∧
  (∀ a b : ℝ, 0 < a → a < b → Tendsto (ringTail a b) atTop (𝓝 0)) ∧
  (∀ a b eps : ℝ, 0 < a → a < b → 0 < eps → ∃ N : ℕ,
    ∀ n k l : ℕ, N ≤ n → scaleWindow a b n k → centralWindow k l →
      |(l:ℝ)/k-1| ≤ eps)

/-- U3.scaling, p.33. Uniform units, nearby weights, and ALL-j masses in each
fixed compact positive perimeter window. The area lattice mesh is 1/n. Weak
convergence is between laws, with no common coupling assumed.
from: U3_units, U3_criticalDisk, E3_7, E3_8. -/
def U3_scaling : Prop :=
  (∀ a b eps : ℝ, 0 < a → a < b → 0 < eps → ∃ N : ℕ, 2 ≤ N ∧
    ∀ n k l : ℕ, N ≤ n → scaleWindow a b n k → centralWindow k l →
      |v k*(16*(k/B n)^2*n)/π^2-1| ≤ eps ∧
      |f k*(k/B n)^2*n*log n-1| ≤ eps ∧
      |f l/f k-1| ≤ eps ∧
      (∀ j : ℤ, j % 2 = (k:ℤ) % 2 →
        |n*volumeMass k j-d (k/B n) (j/(2*(n:ℝ)))| ≤ eps) ∧
      (∀ j : ℤ, j % 2 = (l:ℤ) % 2 →
        |n*volumeMass l j-d (l/B n) (j/(2*(n:ℝ)))| ≤ eps)) ∧
  (∀ (k : ℕ → ℕ) (s : ℝ), 0 < s →
    Tendsto (fun n => k n/B n) atTop (𝓝 s) →
    WeakLimit (fun n => scaledVolumeLaw (k n) (1/(2*(n:ℝ)))) (inverseExponentialLaw s))

/-- U3.constrained, p.33. UNNORMALIZED n-scaled finite measure, all compatible
parities, uniform tests and mass bounds. The last clause gives stability for
any side-area observable within the proved ring error, including the actual
joint cut. from: U3_scaling, U3_ringConcentration, U3_areaError. -/
def U3_constrained : Prop :=
  (∀ (k l : ℕ → ℕ) (s : ℝ), 0 < s →
    Tendsto (fun n => k n/B n) atTop (𝓝 s) →
    (∀ᶠ n in atTop, centralWindow (k n) (l n)) →
    WeakLimit (fun n => constrainedArea n (k n) (l n)) (constrainedLimit s)) ∧
  (∀ a b : ℝ, 0 < a → a < b → ∃ C : ℝ, ∃ N : ℕ, 0 < C ∧
    ∀ n k l : ℕ, N ≤ n → scaleWindow a b n k → centralWindow k l →
      (constrainedArea n k l) (Icc 0 1)ᶜ = 0 ∧
      (constrainedArea n k l univ).toReal ≤ C) ∧
  (∀ a b : ℝ, 0 < a → a < b → ∀ ψ : ℝ × ℝ → ℝ,
    ContinuousOn ψ (Ioi 0 ×ˢ Icc 0 1) → ∀ eps : ℝ, 0 < eps →
    ∃ N : ℕ, ∀ n k l : ℕ, N ≤ n → scaleWindow a b n k → centralWindow k l →
      |(∫ u, ψ (k/B n,u) ∂constrainedArea n k l) -
        ∫ u in Icc (0:ℝ) 1, ψ (k/B n,u)*d (k/B n) u*d (k/B n) (1-u)| ≤ eps) ∧
  (∀ a b : ℝ, 0 < a → a < b → ∀ ψ : ℝ × ℝ → ℝ,
    ContinuousOn ψ (Ioi 0 ×ˢ Icc 0 1) → ∀ eps : ℝ, 0 < eps → ∃ N : ℕ,
    ∀ n k l : ℕ, N ≤ n → scaleWindow a b n k → centralWindow k l →
    ∀ u : RingWord k l × (Disk k × Disk l) → ℝ,
    (∀ q, q.2 ∈ volumeConstraint n k l →
      0 ≤ u q ∧ u q ≤ 1 ∧
      |u q-diskVolume q.2.1/(2*(n:ℝ))| ≤ (k+l:ℕ)/(2*(n:ℝ))) →
    |(n:ℝ)*(∫ q, if q.2 ∈ volumeConstraint n k l then ψ (k/B n,u q) else 0
        ∂ringFillings k l) -
      ∫ v in Icc (0:ℝ) 1, ψ (k/B n,v)*d (k/B n) v*d (k/B n) (1-v)| ≤ eps)
end CriticalFK.S03
