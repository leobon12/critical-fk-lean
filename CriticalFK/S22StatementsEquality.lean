import CriticalFK.S22DefsEquality

noncomputable section
open scoped BigOperators ENNReal Classical
open MeasureTheory
namespace CriticalFK.S22

/-- U11.4a, p.204. Central chunks are disjoint, avoid moves within one of a
full leaf, and have measurable range bins. from: E11.1, L11.3.
The inward rounding and the minimum gap 32 are explicit repairs. -/
def U11_4a : Prop :=
  (∀ l r : ℤ, 32 ≤ r-l →
    (r-l : ℝ) / 8 ≤ (middleChunk l r).card ∧
    (middleChunk l r).card ≤ (r-l : ℝ) / 2 ∧
    ∀ q ∈ middleChunk l r, l+1 < q ∧ q < r-1) ∧
  (∀ l r l' r' : ℤ, r ≤ l' →
    Disjoint (middleChunk l r) (middleChunk l' r')) ∧
  (∀ n : ℕ, ∀ a : ℝ, ∀ k : ℕ,
    MeasurableSet {w : Fin n → ℤ | F10.InRangeBin a (F10.oscillation w) k}) ∧
  (∀ n : ℕ, ∀ w : Fin n → ℤ,
    |(F10.partialSum w n : ℝ)| ≤ F10.oscillation w)

/-- U11.4b, p.205. A row is an affine integer function of the chunk
displacements, even with different endpoint coordinates. from: U11.4a, L11.1,
E11.5. The residual is literally the nonchunk sum; no conditional law is assumed. -/
def U11_4b : Prop :=
  ∀ (e k : ℕ) (H : Finset ℤ) (C : Fin k → Finset ℤ)
    (u v : Fin e → ℤ) (a b : Fin e → Fin 2),
    (∀ j, C j ⊆ H) → Pairwise (fun i j => Disjoint (C i) (C j)) →
    (∀ i j, NoSplit (C j) (u i) ∧ NoSplit (C j) (v i)) →
    (∀ i j, equalityMatrix C u v a b i j ∈ ({-1, 0, 1} : Finset ℤ)) ∧
    (∀ (x : ℤ → Fin 2 → ℤ) i,
      horizonHeight H x (u i) (a i) - horizonHeight H x (v i) (b i) =
      ∑ j : Fin k × Fin 2,
        equalityMatrix C u v a b i j * chunkDisplacement (C j.1) x j.2 +
      (horizonHeight (H \ Finset.univ.biUnion C) x (u i) (a i) -
       horizonHeight (H \ Finset.univ.biUnion C) x (v i) (b i))) ∧
    ∀ (w : Fin e → ℝ) (s : Fin k × Fin 2 → ℝ),
      ∃ D : F09.Minor (equalityMatrix C u v a b), D.size = 0 ∧ D.profit w s = 0

/-- E11.12, p.204. Joint mass of displacement AND bin, uniformly over all
typical counts, displacements and bins. from: L11.8. No division by bin mass. -/
def E11_12 : Prop :=
  ∀ β α : ℝ, 0 < β → β < 1 → 0 < α → α < 1/2 →
  ∃ C : ℝ, 0 < C ∧ ∃ s₀ : ℕ, 8 ≤ s₀ ∧
    ∀ (d : ℕ) (s n : Fin d → ℕ),
      (∀ i, s₀ ≤ s i) →
      (∀ i, α * s i ≤ n i ∧ (n i : ℝ) ≤ (1-α) * s i) →
      ∀ (y : Fin d → ℤ) (k : Fin d → ℕ),
        F10.columnsMass s n y k ≤ ∏ i, ENNReal.ofReal
          (C * (F10.chunkScale (s i))⁻¹ * ((2 : ℝ)^k i)^(-1-β))

/-- L11.8, pp.204–205. The uniform joint bound and an exponentially small
allocation error (the paper uses counts between one quarter and three quarters).
from: E5.1, L5.10, L11.3, U11.4a; X-StableLLT, X-MaxBernstein.
The exact conditional identification remains an S08 obligation; the thinned
word masses here are F10's explicit products, not a law conditioned on a code. -/
def L11_8 : Prop := E11_12 ∧
  ∀ (m : ℕ) (s : Fin m → ℕ),
    (∑ i, F10.atypicalAllocationMass (s i)) ≤
      ∑ i, ENNReal.ofReal (2 * Real.exp (-(s i : ℝ)/8))

/-- L11.9, pp.205–206. Integrable threshold rank is bounded by the profit of
an original integer minor, including the empty minor. from: U11.4b;
X-CauchyBinet. General finite integer matrix, no incidence restriction. -/
def L11_9 : Prop :=
  ∀ (e k : ℕ) (M : Matrix (Fin e) (Fin k) ℤ)
    (w : Fin e → ℝ) (a : Fin k → ℝ),
    (∀ i, 0 < w i) → (∀ j, 0 < a j) →
    Integrable (fun t : ℝ => (F09.thresholdRank M w a t : ℝ)) ∧
    ∃ D : F09.Minor M, F09.rankIntegral M w a ≤ D.profit w a

/-- E11.13, p.205. Integrated rank is at most a nonzero original-minor
profit. from: L11.9. Stated without a maximum-selection convention. -/
def E11_13 : Prop :=
  ∀ (e k : ℕ) (M : Matrix (Fin e) (Fin k) ℤ)
    (w : Fin e → ℝ) (a : Fin k → ℝ),
    (∀ i, 0 < w i) → (∀ j, 0 < a j) →
    ∃ D : F09.Minor M, F09.rankIntegral M w a ≤ D.profit w a

/-- U11.4c, p.206. Integer-image slab counting. from: U11.4b.
Repair: use injectivity and count integer outputs, so arbitrary nonnegative
widths work and neither unimodularity nor a width/dimension hypothesis is needed. -/
def U11_4c : Prop :=
  ∀ (k : ℕ) (A : Matrix (Fin k) (Fin k) ℤ), A.det ≠ 0 →
    Function.Injective A.mulVec ∧
    ∀ (w b : Fin k → ℝ) (S : Finset (Fin k → ℤ)),
      (∀ i, 0 ≤ w i) →
      (∀ x ∈ S, ∀ i, |((A.mulVec x) i : ℝ) - b i| ≤ w i) →
      (S.card : ℝ) ≤ ∏ i, (2 * w i + 1)

/-- U11.4d, p.206. Coordinate-labelled forest rank. from: U11.4a, U11.4b,
L11.4, L11.5, E11.1. F09.ForestBand specifies the actual block-shift map, not a
rank lower bound; the first unshiftable block is a root. -/
def U11_4d : Prop :=
  ∀ (e k : ℕ) (M : Matrix (Fin e) (Fin k) ℤ) (w : Fin e → ℝ)
    (a : Fin k → ℝ) (F : F09.ForestBand M w a) (t : ℝ),
    t ∈ Set.Icc F.lower F.upper → F.precise.card ≤ F09.thresholdRank M w a t

/-- P11.10, p.206. General equality extraction retaining summable bins.
from: E11.12, L11.9, U11.4c, U11.4d, E11.1, E11.5.
This is the paper's arbitrary-mass lemma, so its joint pointwise envelope is a
natural input; it does not assume E11.12 for the raw law as a proposition. -/
def P11_10 : Prop :=
  ∀ (e k h : ℕ) (M : Matrix (Fin e) (Fin k) ℤ) (w : Fin e → ℝ)
    (a B : Fin k → ℝ) (shift : Fin e → ℝ) (C β g : ℝ),
    (∀ i, 1 ≤ w i) → (∀ j, 1 ≤ a j) → (∀ j, 1 ≤ B j) → 0 ≤ C → 0 ≤ g →
    ∀ (bands : Fin h → F09.ForestBand M w a) (lost : Fin h → ℕ),
      (∀ j, g ≤ (bands j).upper - (bands j).lower) →
      Pairwise (fun i j => Disjoint
        (Set.Ioc (bands i).lower (bands i).upper)
        (Set.Ioc (bands j).lower (bands j).upper)) →
      (∀ j, (bands j).forest.size - lost j ≤ (bands j).precise.card) →
      ∀ (S : Finset (Fin k → ℤ)) (p : (Fin k → ℤ) → ℝ),
        (∀ x ∈ S, F09.InSlabs M w a B shift x) →
        (∀ x ∈ S, p x ≤ C^k * ∏ j, (a j)⁻¹ * (B j)^(-1-β)) →
        (∃ D : F09.Minor M,
          g * ∑ j, ((bands j).forest.size - lost j : ℕ) ≤ D.profit w a) ∧
        (∑ x ∈ S, p x ≤ (3*C)^k *
          Real.exp (-(g * ∑ j, ((bands j).forest.size - lost j : ℕ))) *
          ∏ j, (B j)^(-β))

/-- E11.14, p.206. Positive-rank gains dominate the printed signed sum.
from: P11.10. Empty levels and negative signed summands are retained. -/
def SignedRankGain : Prop :=
  ∀ (h : ℕ) (g : ℝ) (v c l : Fin h → ℕ), 0 ≤ g →
    g * ∑ j, ((v j : ℝ) - c j - l j) ≤
      g * ∑ j, ((v j - c j - l j : ℕ) : ℝ)

/-- E11.14, p.206. An original minor realizes at least the printed signed
forest gain. from: P11.10, SignedRankGain. Here forest.size is v-c and lost is
l; negative summands are retained in the printed bound. -/
def E11_14 : Prop :=
  ∀ (e k h : ℕ) (M : Matrix (Fin e) (Fin k) ℤ) (w : Fin e → ℝ)
    (a : Fin k → ℝ) (g : ℝ),
    (∀ i, 0 < w i) → (∀ j, 0 < a j) → 0 ≤ g →
    ∀ (bands : Fin h → F09.ForestBand M w a) (lost : Fin h → ℕ),
      (∀ j, g ≤ (bands j).upper-(bands j).lower) →
      Pairwise (fun i j => Disjoint (Set.Ioc (bands i).lower (bands i).upper)
        (Set.Ioc (bands j).lower (bands j).upper)) →
      (∀ j, (bands j).forest.size-lost j ≤ (bands j).precise.card) →
      ∃ D : F09.Minor M,
        g * (∑ j, (((bands j).forest.size : ℝ)-(lost j : ℝ))) ≤ D.profit w a

end CriticalFK.S22
