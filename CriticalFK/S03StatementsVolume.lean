import CriticalFK.S03DefsAnalytic
import CriticalFK.S03DefsKernels

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology ENNReal
namespace CriticalFK.S03

/-- U3.densityLimit, p.32. Fixed positive Laplace parameter, triangular-array
spectral limit, global domination on the positive-y part and exponentially small
negative-y part. Repair: the local O(1) arcsine error is not asserted uniformly
for all v. from: E3_4, E3_5, U3_criticalDisk, U3_endpoint. -/
def U3_densityLimit : Prop := ∀ lam : ℝ, 0 < lam →
  Tendsto (fun p : ℕ => (p:ℝ)*alpha (nearCritical lam p) (spectralCut (nearCritical lam p))/cStar)
    atTop (𝓝 (densityThreshold lam)) ∧
  (∀ u : ℝ, densityThreshold lam < u →
    Tendsto (fun p : ℕ => (p:ℝ)/(cStar*log p)*r (nearCritical lam p) ((u*cStar/p)^2))
      atTop (𝓝 (sqrt (u^2-densityThreshold lam^2)/π^2))) ∧
  (∃ C eps : ℝ, ∃ P : ℕ, 0 < C ∧ 0 < eps ∧ eps < 1 ∧ 2 ≤ P ∧
    ∀ p : ℕ, P ≤ p →
      (∀ u : ℝ, 0 ≤ u →
        alpha (nearCritical lam p) (spectralCut (nearCritical lam p)) ≤ u*cStar/p →
        u*cStar/p ≤ c (nearCritical lam p) →
        0 ≤ (p:ℝ)/(cStar*log p)*r (nearCritical lam p) ((u*cStar/p)^2) ∧
        (p:ℝ)/(cStar*log p)*r (nearCritical lam p) ((u*cStar/p)^2) ≤ C*u ∧
        (c (nearCritical lam p)/cStar-u/p)^p ≤ C*exp (-u)) ∧
      |(∫ y in (spectralCut (nearCritical lam p)).left..0,
        (y/cStar)^p*(spectralCut (nearCritical lam p)).rho y)| ≤ C*(1-eps)^p) ∧
  Tendsto (fun p => F p (nearCritical lam p)/F p X) atTop
    (𝓝 (∫ u in Ioi (densityThreshold lam), exp (-u)*sqrt (u^2-densityThreshold lam^2)))

/-- E3.7, p.31. Weak convergence on the Borel real line, through integer
perimeters, to π²/(8E); probability and the density identification are explicit.
from: L3_5 (same assertion; its proof uses U3_densityLimit). -/
def E3_7 : Prop :=
  (∀ p : ℕ, IsProbabilityMeasure (criticalDisk p)) ∧
  IsProbabilityMeasure (inverseExponentialLaw (π/sqrt 8)) ∧
  (exponentialLaw.map (fun u : ℝ => π^2/(8*u)) = inverseExponentialLaw (π/sqrt 8)) ∧
  WeakLimit (fun p => scaledVolumeLaw p (v p)) (inverseExponentialLaw (π/sqrt 8))

/-- L3.5, pp.31–32. Disk-volume limit, with neither common coupling nor moment
convergence asserted. from: U3_densityLimit, Laplace tightness/uniqueness. -/
def L3_5 : Prop := E3_7

/-- U3.smooth, p.32. First differences, gasket error, summability, and uniform
nearby/comparable-perimeter likelihood ratios. Integer displacement avoids
truncated subtraction in the relative estimate.
from: E3_4, U3_endpoint, U3_criticalDisk, U3_gasketWeights. -/
def U3_smooth : Prop :=
  (∃ C : ℝ, ∃ P : ℕ, 0 < C ∧ 1 ≤ P ∧ ∀ i : ℕ, P ≤ i →
    |f (i+1)-f i| ≤ C*f i/i ∧ |gTilde i-2*f i| ≤ C*f i/sqrt i) ∧
  Summable (fun i : ℕ => (i:ℝ)*|gTilde i-2*f i|) ∧
  (∀ a b : ℝ, 0 < a → a < b → ∃ C : ℝ, 0 < C ∧
    ∀ i j : ℕ, 1 ≤ i → a*i ≤ j → (j:ℝ) ≤ b*i → f j/f i ≤ C) ∧
  (∃ C : ℝ, 0 < C ∧ ∀ i j : ℕ, 1 ≤ i → |(j:ℝ)-i| ≤ (i:ℝ)/2 →
    |f j/f i-1| ≤ C*|(j:ℝ)-i|/i)

/-- U3.peelingKernel, p.32. Exact disjoint bridge/face probabilities, normalized
at every positive perimeter. The formulas are in peelProbability; this obligation
includes their nonnegativity, total mass, and fresh product law for case fillings.
Concrete occurrence extraction is the S08 interface used by U3_fresh.
from: E3_3, U3_fresh, U3_smooth. -/
def U3_peelingKernel : Prop :=
  (∀ m : ℕ, 1 ≤ m → (∀ e, 0 ≤ peelProbability m e) ∧
    HasSum (peelProbability m) 1 ∧ (∑' j, perimeterKernel m j) = 1) ∧
  (∀ m i : ℕ, 2*i+2 ≤ m →
    peelProbability m (.bridge i) =
      (if 2*i+2=m then 1 else 2)*F i X*F (m-i-2) X/F m X) ∧
  (∀ m k : ℕ, 1 ≤ m → peelProbability m (.face k) = g (k+1) X*F (m+k-1) X/F m X)

/-- U3.inverseMoment, p.32. One-step inverse moment and the stopped hitting
bound. The signed first moment is NOT assumed integrable.
from: U3_peelingKernel, U3_smooth. -/
def U3_inverseMoment : Prop := ∀ a : ℝ, 0 < a →
  ∃ C : ℝ, ∃ P : ℕ, 0 < C ∧ 4 ≤ P ∧
    (∀ m : ℕ, P ≤ m →
      Summable (fun e : PeelCase => peelProbability m e*(retainedPerimeter m e:ℝ)^(-a)) ∧
      (∑' e : PeelCase, peelProbability m e*(retainedPerimeter m e:ℝ)^(-a)) ≤
        (m:ℝ)^(-a)*(1+C*log m/m)) ∧
    (∀ (p T : ℕ) (s : ℝ), (P:ℝ) ≤ s → s ≤ p → (T:ℝ) ≤ s/log s →
      hittingMass s T p ≤ ENNReal.ofReal (C*(s/p)^a))

/-- U3.fourier, pp.32–33. Uniform polynomial characteristic-function decay
away from the parity frequencies, plus the explicit stopped-exploration bound.
Repair G5: the residual filling factor is retained before taking absolute values;
only nonnegative products are used in the stopped contraction.
from: U3_inverseMoment, U3_fresh, E3_7, E3_2. -/
def U3_fourier : Prop := ∀ a : ℝ, 0 < a →
  ∃ C K delta q₀ c₁ c₂ : ℝ, ∃ P : ℕ,
    0 < C ∧ 0 < K ∧ 0 < delta ∧ delta < π/2 ∧ exp 1 < q₀ ∧
    0 < c₁ ∧ 0 < c₂ ∧ c₂ < 1 ∧ 2 ≤ P ∧
    (∀ p : ℕ, P ≤ p → ∀ theta : ℝ,
      K*v p ≤ |theta| → |theta| ≤ π/2 →
      ‖diskChar p theta‖ ≤ C*(v p/|theta|)^(a/4)) ∧
    (∀ (p : ℕ) (q : ℝ), P ≤ p → q₀ ≤ q →
      K*v p ≤ log q^2/q^2 → log q^2/q^2 ≤ delta →
      10*q ≤ sqrt (p*q) →
      0 ≤ 1-c₁*c₂*log q/q ∧
      ‖diskChar p (log q^2/q^2)‖ ≤ C*(q/p)^(a/2) +
        (1-c₁*c₂*log q/q)^⌊sqrt (p*q)/log (sqrt (p*q))⌋₊)

/-- E3.8, p.32. Full all-j uniform local limit on the span-two lattice.
Negative j are included, h is zero there, and p≥2 eventually avoids v₁=0.
from: L3_6 (same local assertion; proof uses E3_7 and U3_fourier). -/
def E3_8 : Prop := ∀ eps : ℝ, 0 < eps → ∃ P : ℕ, 2 ≤ P ∧
  ∀ p : ℕ, P ≤ p → ∀ j : ℤ, j % 2 = (p:ℤ) % 2 →
    |volumeMass p j/(2*v p)-h (v p*j)| ≤ eps

/-- Explicit lattice support. from: U3_disk (triangle incidence counting). -/
def volume_parity : Prop := ∀ p : ℕ, ∀ j : ℤ,
  (j < 0 ∨ j % 2 ≠ (p:ℤ) % 2) → volumeMass p j = 0

/-- L3.6, pp.32–33. Uniform LLT and exact parity support.
from: E3_8, volume_parity; the analytic proof uses E3_7, U3_fourier. -/
def L3_6 : Prop := E3_8 ∧ volume_parity
end CriticalFK.S03
