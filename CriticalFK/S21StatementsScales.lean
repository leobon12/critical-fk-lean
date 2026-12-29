import CriticalFK.S21DefsCounting
import CriticalFK.S21StatementsRegularity

/-! Named specifications, pp.197–199. These are propositions, not axioms.
All limits hold after fixing R; errors are uniform over the indicated indices. -/
noncomputable section
open scoped BigOperators ENNReal Topology Classical
open MeasureTheory Filter
namespace CriticalFK.S21

/-- E11.1, p.197: scales diverge polynomially, their logarithms are comparable,
and fixed shifts have the stated ratios. from: D10.2, D10.8, E9.13, L5.10.
The explicit numerical normalization is the general-owner interface. -/
def ScaleBounds : Prop := ∀ (a : ScaleSequence), a.Admissible → ∀ R : ℕ, 2 ≤ R →
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
  (∀ H : ℕ, ∀ᶠ n in atTop, ∀ j ≤ (a.scale R n).J + H,
    (a.pStar n) ^ c ≤ (a.scale R n).r j ∧
    c * Real.log (a.pStar n) ≤ Real.log ((a.scale R n).r j) ∧
    Real.log ((a.scale R n).r j) ≤ C * Real.log (a.pStar n) ∧
    0 < (a.scale R n).P j) ∧
  (∀ h : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    ∀ j ≤ (a.scale R n).J,
      (a.scale R n).r (j + h) / (a.scale R n).r j = (R : ℝ) ^ (-(h : ℤ)) ∧
      (a.scale R n).P (j + h) / (a.scale R n).P j =
        (R : ℝ) ^ (-(h : ℤ)) *
          (1 - h * Real.log R / Real.log ((a.scale R n).r j)) ∧
      |(a.scale R n).P (j + h) / (a.scale R n).P j - (R : ℝ) ^ (-(h : ℤ))| ≤ ε)

/-- E11.1, p.197, including signed shifts and rounding errors.
from: ScaleBounds, SignedScaleRatios; D10.2, D10.8, E9.13, L5.10. -/
def E11_1 : Prop := ScaleBounds ∧ SignedScaleRatios

/-- E11.2, p.197: disjoint assignments, explicit endpoint/gap loss, and exact
phase averaging. from: E11.1. Empty assignment intervals are permitted. -/
def E11_2 : Prop := ∀ K h φ : ℕ, 0 < K → φ < K → ∀ lo hi : ℤ, lo ≤ hi →
  (∀ i i', IsProbe K φ lo hi i → IsProbe K φ lo hi i' → i ≠ i' →
    Disjoint (assignedLevels K h i) (assignedLevels K h i')) ∧
  ((Finset.Icc lo hi \ ((Finset.Icc lo hi).filter
    (fun i => IsProbe K φ lo hi i)).biUnion (assignedLevels K h)).card ≤
      2 * K + (3 + h) * ((hi - lo).toNat / K + 2)) ∧
  (∀ f : ℤ → ℝ,
    (∑ ψ ∈ Finset.range K, ∑ i ∈ (Finset.Icc lo hi).filter
      (fun i => IsProbe K ψ lo hi i), f i) = ∑ i ∈ Finset.Icc lo hi, f i)

/-- D11.2-Code, p.199: common translated grids nest and admit finite two-root
codes, retaining labeled coincidences. from: E11.1, E11.2, U11.1-Tags. -/
def D11_2_Code : Prop := ∀ (s : Scales), 0 < s.T → 2 ≤ s.R →
  (∀ (U t : ℝ) (j : ℕ),
    gridBox (s.r j) U t = gridBox (s.r (j + 1)) U t / (s.R : ℤ)) ∧
  (∀ (n : ℕ) (F : Leaves n) (U : ℝ),
    0 ≤ U → U < s.T → (∀ e, 0 ≤ F.time e ∧ (F.time e : ℝ) ≤ s.T ∧ F.depth e ≤ s.J) →
    ∃ c : AddressCode s.R s.J n 1 1, Encodes c F s U) ∧
  (∀ (t : ℝ) (j : ℕ), Measurable (fun U => gridBox (s.r j) U t)) ∧
  gridTranslation s.T Set.univ = 1

/-- E11.3, p.199: volume is g times an integer total, with sharp elementary
count bounds and only polynomially many totals in the regime. from: D11.2-Code. -/
def E11_3 : Prop := ∀ (n : ℕ) (F : Leaves n) (s : Scales) (U : ℝ),
  F.V s U = s.g * ∑ j ∈ Finset.range (s.J + 1), (F.m s U j : ℝ) ∧
  F.total s U ≤ n * (s.J + 1) ∧
  ((∃ e, s.J ≤ F.depth e) → s.J + 1 ≤ F.total s U)

/-- L11.2, p.199: finite entropy, leading coefficient exactly one in log R.
from: D11.2-Code, E11.3, U11.1-Tags. Finite tags/base offsets are explicit.
The n=0 convention uses the unique empty code, not log(0). -/
def FiniteCodeEntropy : Prop := ∃ C : ℝ, 0 < C ∧ ∀ R J n A B D : ℕ,
  2 ≤ R → 0 < A → 0 < B → 0 < D → ∀ depth : Fin n → ℕ,
  (∀ e, depth e ≤ J) →
  (∀ j, (Finset.univ.filter fun e => depth e = j).card ≤ D) → ∀ S : ℕ,
  (codeCount R J n A B depth S : ℝ) ≤
    Real.exp (Real.log R * S + C * S + entropyRemainder C D n A B S)

/-- E11.4, p.199: uniform o(N+V), including all admissible count fibers.
from: L11.2. R is fixed before the sequence limit. -/
def E11_4 : Prop := ∃ C : ℝ, 0 < C ∧ ∀ R A B D : ℕ,
  2 ≤ R → 0 < A → 0 < B → 0 < D →
  ∀ (N : ℕ → ℝ) (n J : ℕ → ℕ), Tendsto N atTop atTop →
  Tendsto (fun k => (n k : ℝ) / N k) atTop (𝓝 0) →
  ∃ η : ℕ → ℝ, UniformError η ∧ ∀ᶠ k in atTop,
    ∀ depth : Fin (n k) → ℕ, (∀ e, depth e ≤ J k) →
      (∀ j, (Finset.univ.filter fun e => depth e = j).card ≤ D) → ∀ S : ℕ,
    (codeCount R (J k) (n k) A B depth S : ℝ) ≤
      Real.exp (Real.log R * S + C * S + η k * (N k + Real.log R * S))

/-- L11.2, p.199: the finite entropy bound and its uniform asymptotic form.
from: FiniteCodeEntropy, E11.4, D11.2-Code, E11.3, U11.1-Tags. -/
def L11_2 : Prop := FiniteCodeEntropy ∧ E11_4

/-- U11.2-Representatives, p.199: only the last-large-move representative is
licensed. The full erased range controls every endpoint displacement.
from: L11.1, D11.2-Code. Deterministic for every finite word. -/
def RepresentativeDisplacement : Prop :=
  ∀ (X : ℤ → Fin 2 → ℤ) (a q b : ℤ) (P : ℝ), a ≤ q → q ≤ b → 0 < P →
    a ≤ representative X a q P ∧ representative X a q P ≤ q ∧
    (∀ c, |(X q c : ℝ) - X (representative X a q P) c| ≤ erasedRange X a b P) ∧
    ∀ (t : ℤ) (c c' : Fin 2) (w : ℝ),
      |(X t c : ℝ) - X q c'| ≤ w →
      |(X t c : ℝ) - X (representative X a q P) c'| ≤ w + erasedRange X a b P

/-- U11.2-Representatives, p.199: both comparison and outward-wall transfer.
from: RepresentativeDisplacement, RepresentativeWallTransfer; L11.1,
D11.2-Code. No move across an erased jump is made for free. -/
def U11_2_Representatives : Prop := RepresentativeDisplacement ∧ RepresentativeWallTransfer

/-- E11.5, p.199: logarithmic integer bins and exact tolerances, including zero
erasure. from: U11.2-Representatives. -/
def E11_5 : Prop := ∀ G C P L : ℝ, 0 ≤ G → 0 < C → 0 < P →
  Real.log (1 + G) ≤ erasureBin G ∧
  (erasureBin G : ℝ) < Real.log (1 + G) + 1 ∧
  G ≤ Real.exp (erasureBin G) ∧
  C * P * (Real.exp (Real.sqrt L) + G) ≤ rowTolerance C P L (erasureBin G)

end CriticalFK.S21
