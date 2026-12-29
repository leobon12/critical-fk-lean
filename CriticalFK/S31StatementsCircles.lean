import CriticalFK.S31Defs

/-! Dependencies are comments, never premises.
All circle variables are the actual total `IGBlueprint.quantumCircle` of S01. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S31

/-- A1: centered joint Gaussianity and exact covariances on interior circles.
from: GFF covariance, circle potential and the harmonic mean value property.
Truth test: x=y gives variance s+log(conformal radius), not s. -/
def A1_ExactCovariance : Prop :=
  ∀ (z : ℂ) (r : ℝ) (K : Set ℂ) (t₀ : ℝ), Admissible z r K t₀ →
    IsGaussianProcess (fun p : K × Ici t₀ =>
      fun h : Fld (S01.diskWindow z r) => circle h p.1 p.2) (S01.diskLaw z r) ∧
    (∀ x ∈ K, ∀ s ≥ t₀,
      (∫ h, circle h x s ∂S01.diskLaw z r) = 0 ∧
      MemLp (fun h => circle h x s) 2 (S01.diskLaw z r)) ∧
    (∀ x ∈ K, ∀ s ≥ t₀, ∀ t ≥ t₀,
      cov[fun h => circle h x s, fun h => circle h x t; S01.diskLaw z r] =
        min s t + diskRegular z r x x) ∧
    ∀ x ∈ K, ∀ y ∈ K, ∀ s ≥ t₀, ∀ t ≥ t₀,
      Real.exp (-s) + Real.exp (-t) ≤ ‖x - y‖ →
      cov[fun h => circle h x s, fun h => circle h y t; S01.diskLaw z r] =
        diskGreen z r x y

/-- A2: path laws, independence from the entire available one-point past, and
joint independence of the two future paths from the starting pair.
from: A1_ExactCovariance, A3_Regularity, Gaussian independence.
Truth test: only s∈[t₀,u] is an available past; no outside-disk circles are used. -/
def A2_BrownianSplitting : Prop :=
  ∀ (z : ℂ) (r : ℝ) (K : Set ℂ) (t₀ : ℝ), Admissible z r K t₀ →
  ∀ u ≥ t₀,
    (∀ x ∈ K,
      AEMeasurable (circlePath (U := S01.diskWindow z r) x u) (S01.diskLaw z r) ∧
      (S01.diskLaw z r).map (circlePath x u) = brownLaw ∧
      IndepFun (circlePath x u)
        (fun h : Fld (S01.diskWindow z r) => fun s : Icc t₀ u => circle h x s)
        (S01.diskLaw z r) ∧
      (∀ᵐ h ∂S01.diskLaw z r, ∀ t : ℝ≥0,
        circlePath x u h t = circle h x (u + t) - circle h x u)) ∧
    ∀ x ∈ K, ∀ y ∈ K, 2 * Real.exp (-u) ≤ ‖x - y‖ →
      (S01.diskLaw z r).map (fun h =>
        ((circle h x u, circle h y u), (circlePath x u h, circlePath y u h))) =
      ((S01.diskLaw z r).map (fun h => (circle h x u, circle h y u))).prod
        (brownLaw.prod brownLaw)

/-- A3: jointly measurable raw circles and simultaneous continuity on the patch.
from: the raw circle approximation and Gaussian increment bounds.
Truth test: continuity holds on one common probability-one event. -/
def A3_Regularity : Prop :=
  ∀ (z : ℂ) (r : ℝ), 0 < r →
    Measurable (fun p : Fld (S01.diskWindow z r) × ℂ × ℝ => circle p.1 p.2.1 p.2.2) ∧
    ∀ (K : Set ℂ) (t₀ : ℝ), Admissible z r K t₀ →
      ∀ᵐ h ∂S01.diskLaw z r,
        ContinuousOn (fun p : ℂ × ℝ => circle h p.1 p.2) (K ×ˢ Ici t₀)

/-- A3/D: uncountable raw events are measurable in the completed law; masses
are a.e. measurable and spatially integrable. No unjustified Borel claim for
uncountable quantification on exceptional discontinuous fields.
from: A3_Regularity, countable dense times and centers, Tonelli. -/
def A3_Masses : Prop :=
  ∀ (z : ℂ) (r : ℝ) (K : Set ℂ) (t₀ : ℝ), Admissible z r K t₀ →
  ∀ b > 0, (NullMeasurableSet (ceiling (U := S01.diskWindow z r) K t₀ b)
    (S01.diskLaw z r)) ∧
  ∀ n ≥ t₀, ∀ T ≥ n, ∀ δ ∈ Icc (0 : ℝ) 1,
    (∀ x ∈ K,
      NullMeasurableSet {h : Fld (S01.diskWindow z r) | goodEvent b n T h x}
        (S01.diskLaw z r) ∧
      NullMeasurableSet {h : Fld (S01.diskWindow z r) | aliveEvent b t₀ T h x}
        (S01.diskLaw z r)) ∧
    ∀ f : C(ℂ, ℝ), NonnegTest K f →
      ∀ N ∈ ({goodDensity b n δ T, goodSHDensity b n T,
        badDensity b t₀ n δ T, badSHDensity b t₀ n T,
        truncatedDensity b t₀ δ T, exponential (2 - δ) T,
        (fun h x => (2 * T - circle h x T) * exponential 2 T h x),
        (fun h x => exponential (2 - δ) T h x * weight δ (max 0 (deficit b h x T)))} :
          Set (Fld (S01.diskWindow z r) → ℂ → ℝ)),
        AEMeasurable (mass f N) (S01.diskLaw z r) ∧
        (∀ᵐ h ∂S01.diskLaw z r, Integrable (fun x => f x * N h x) volume) ∧
        Integrable (mass f N) (S01.diskLaw z r)

/-- C1: conditional expectations expressed by bounded measurable tests, so no
conditioning on the null event B_n=β. The initial barrier is already in brownQ.
from: A2_BrownianSplitting, finite-time Cameron–Martin. -/
def C1_Conditional : Prop :=
  ∀ (z : ℂ) (r : ℝ) (K : Set ℂ) (t₀ : ℝ), Admissible z r K t₀ →
  ∀ b > 0, ∀ n ≥ t₀, ∀ T ≥ n, ∀ δ ∈ Icc (0 : ℝ) 1, ∀ x ∈ K,
  ∀ F : ℝ → ℝ, Measurable F → (∀ β, |F β| ≤ 1) →
    (∫ h, F (circle h x n) * goodDensity b n δ T h x ∂S01.diskLaw z r) =
      ∫ h, F (circle h x n) * phi b n δ T (circle h x n) ∂S01.diskLaw z r ∧
    (∫ h, F (circle h x n) * goodSHDensity b n T h x ∂S01.diskLaw z r) =
      ∫ h, F (circle h x n) * phiSH b n T (circle h x n) ∂S01.diskLaw z r

/-- C1: exact far-pair factorization, including both SH combinations.
from: A2_BrownianSplitting, C1_Conditional. -/
def C1_Factorization : Prop :=
  ∀ (z : ℂ) (r : ℝ) (K : Set ℂ) (t₀ : ℝ), Admissible z r K t₀ →
  ∀ b > 0, ∀ n ≥ t₀, ∀ x ∈ K, ∀ y ∈ K,
  Real.exp (1 - n) ≤ ‖x - y‖ →
  ∀ δ ∈ Icc (0 : ℝ) 1, ∀ δ' ∈ Icc (0 : ℝ) 1, ∀ T ≥ n, ∀ T' ≥ n,
    (∫ h, goodDensity b n δ T h x * goodDensity b n δ' T' h y ∂S01.diskLaw z r) =
      (∫ h, phi b n δ T (circle h x n) * phi b n δ' T' (circle h y n) ∂S01.diskLaw z r) ∧
    (∫ h, goodSHDensity b n T h x * goodDensity b n δ' T' h y ∂S01.diskLaw z r) =
      (∫ h, phiSH b n T (circle h x n) * phi b n δ' T' (circle h y n) ∂S01.diskLaw z r) ∧
    (∫ h, goodSHDensity b n T h x * goodSHDensity b n T' h y ∂S01.diskLaw z r) =
      (∫ h, phiSH b n T (circle h x n) * phiSH b n T' (circle h y n) ∂S01.diskLaw z r)

/-- C1: four independently tending parameters, and the two SH constants.
from: C1_Factorization, B3_JointLimit, B4_SHLimit, Gaussian domination. -/
def C1_FarLimits : Prop :=
  ∀ (z : ℂ) (r : ℝ) (K : Set ℂ) (t₀ : ℝ), Admissible z r K t₀ →
  ∀ b > 0, ∀ n ≥ t₀, ∀ x ∈ K, ∀ y ∈ K, Real.exp (1 - n) ≤ ‖x - y‖ →
    Tendsto (fun p : (ℝ × ℝ) × (ℝ × ℝ) => ∫ h,
      goodDensity b n p.1.1 p.1.2 h x * goodDensity b n p.2.1 p.2.2 h y
      ∂S01.diskLaw z r) (criticalFilter ×ˢ criticalFilter) (𝓝 (pairLimit z r b n x y)) ∧
    Tendsto (fun p : ℝ × (ℝ × ℝ) => ∫ h,
      goodSHDensity b n p.1 h x * goodDensity b n p.2.1 p.2.2 h y
      ∂S01.diskLaw z r) (atTop ×ˢ criticalFilter)
        (𝓝 (pairLimit z r b n x y / Real.sqrt (2 * Real.pi))) ∧
    Tendsto (fun p : ℝ × ℝ => ∫ h,
      goodSHDensity b n p.1 h x * goodSHDensity b n p.2 h y
      ∂S01.diskLaw z r) (atTop ×ˢ atTop)
        (𝓝 (pairLimit z r b n x y / (2 * Real.pi)))

/-- C2: deterministic suppression and uniform one-point first moments.
from: weight≤2R, γ∈[1,2], C1_Conditional, B1, B4_Survival.
Truth test: the untruncated tilted w moment is bounded by min(δT+√T,1/δ),
not by δT+√T alone. -/
def C2_OnePoint : Prop :=
  ∀ (z : ℂ) (r : ℝ) (K : Set ℂ) (t₀ : ℝ), Admissible z r K t₀ →
  ∀ b > 0, ∃ C > 0, ∀ n ≥ t₀, ∀ T ≥ 2 * n, ∀ δ ∈ Icc (0 : ℝ) 1, ∀ x ∈ K,
    (∀ h : Fld (S01.diskWindow z r),
      0 ≤ goodDensity b n δ T h x ∧
      goodDensity b n δ T h x ≤ C * Real.exp (2 * T - barrier T / 2) ∧
      0 ≤ goodSHDensity b n T h x ∧
      goodSHDensity b n T h x ≤ C * Real.sqrt T * Real.exp (2 * T - barrier T / 2)) ∧
    (∫ h, goodDensity b n δ T h x ∂S01.diskLaw z r) ≤ C * Real.sqrt n ∧
    (∫ h, goodSHDensity b n T h x ∂S01.diskLaw z r) ≤ C * Real.sqrt n

/-- C2 repaired: one near-pair estimate covers every ordering of T,T',u,2u.
An arbitrary fixed polynomial absorbs the short remaining-time SH factors.
from: A2, B1, B4_Survival, C2_OnePoint and split at u=log(1/|x-y|)+1. -/
def C2_NearPairs : Prop :=
  ∀ (z : ℂ) (r : ℝ) (K : Set ℂ) (t₀ : ℝ), Admissible z r K t₀ →
  ∀ b > 0, ∃ C > 0, ∃ c > 0, ∃ p : ℕ,
  ∀ n ≥ 2 * t₀ + 2, ∀ x ∈ K, ∀ y ∈ K, x ≠ y → ‖x - y‖ < Real.exp (1 - n) →
  ∀ k k' : Option ℝ, KindOK k → KindOK k' → ∀ T ≥ 2 * n, ∀ T' ≥ 2 * n,
    Integrable (fun h => density b n k T h x * density b n k' T' h y) (S01.diskLaw z r) ∧
    (∫ h, density b n k T h x * density b n k' T' h y ∂S01.diskLaw z r) ≤
      nearEnvelope C c p x y

/-- C3: an integrable dominating kernel for all three kinds of pair moments,
with a diagonal integral tending to zero as n→∞; constants precede n.
from: C1, C2_NearPairs, polar integration of polynomial(u) exp(-c u^(1/8)). -/
def C3_Domination : Prop :=
  ∀ (z : ℂ) (r : ℝ) (K : Set ℂ) (t₀ : ℝ), Admissible z r K t₀ →
  ∀ b > 0, ∃ H : ℝ → ℂ × ℂ → ℝ, ∃ ε : ℝ → ℝ,
    Tendsto ε atTop (𝓝 0) ∧ ∀ n ≥ 2 * t₀ + 2,
      (∀ q, 0 ≤ H n q) ∧ Integrable (H n) (pairVolume K) ∧ 0 ≤ ε n ∧
      (∫ q in {q : ℂ × ℂ | ‖q.1 - q.2‖ < Real.exp (1 - n)},
        H n q ∂pairVolume K) ≤ ε n ∧
      ∀ x ∈ K, ∀ y ∈ K, x ≠ y → ∀ k k' : Option ℝ,
      KindOK k → KindOK k' → ∀ T ≥ 2 * n, ∀ T' ≥ 2 * n,
        (∫ h, density b n k T h x * density b n k' T' h y ∂S01.diskLaw z r) ≤ H n (x,y)

/-- C4: an eventual-bound formulation of limsup, including an arbitrary ζ>0.
from: C1_FarLimits, C3_Domination, Fubini and expansion of the square.
The uniform test bound M is explicit; f=0 is allowed. -/
def C4_L2Cauchy : Prop :=
  ∀ (z : ℂ) (r : ℝ) (K : Set ℂ) (t₀ : ℝ), Admissible z r K t₀ →
  ∀ b > 0, ∃ ε : ℝ → ℝ, Tendsto ε atTop (𝓝 0) ∧
  ∀ n ≥ 2 * t₀ + 2, 0 ≤ ε n ∧
  ∀ f : C(ℂ, ℝ), NonnegTest K f → ∀ M ≥ 0, (∀ x, |f x| ≤ M) →
    (∀ k : Option ℝ, KindOK k → ∀ T ≥ 2 * n,
      MemLp (mass f (density (U := S01.diskWindow z r) b n k T)) 2 (S01.diskLaw z r)) ∧
    (∀ ζ > 0, ∀ᶠ p : (ℝ × ℝ) × (ℝ × ℝ) in criticalFilter ×ˢ criticalFilter,
      (∫ h, (mass f (goodDensity b n p.1.1 p.1.2) h -
        mass f (goodDensity b n p.2.1 p.2.2) h) ^ 2 ∂S01.diskLaw z r) ≤ 4 * M ^ 2 * ε n + ζ) ∧
    (∀ ζ > 0, ∀ᶠ p : ℝ × ℝ in atTop ×ˢ atTop,
      (∫ h, (mass f (goodSHDensity b n p.1) h -
        mass f (goodDensity b n 0 p.2) h / Real.sqrt (2 * Real.pi)) ^ 2
          ∂S01.diskLaw z r) ≤ 4 * M ^ 2 * ε n + ζ)

/-- D: strict ceilings exhaust probability one. The t₀ chosen here is used in D2.
from: S01.U2_1_Ceiling, replacing b by b-1, compact patch continuity. -/
def D1_Ceilings : Prop :=
  ∀ (z : ℂ) (r : ℝ), 0 < r → ∀ K : Set ℂ,
  IsCompact K → K ⊆ Metric.ball z r → ∃ t₀ : ℝ,
    Admissible z r K t₀ ∧
    Tendsto (fun b => S01.diskLaw z r (ceiling K t₀ b)) atTop (𝓝 1)

/-- D: exact decomposition only on the strict ceiling, and nonnegative bad means
uniform in δ and T. C is independent of n,T,δ,f,M.
from: B2_LateVisits, B4_LateVisits, A2, Gaussian starting value moments. -/
def D2_BadMass : Prop :=
  ∀ (z : ℂ) (r : ℝ) (K : Set ℂ) (t₀ : ℝ), Admissible z r K t₀ →
  ∀ b > 0, ∃ C > 0, ∀ n ≥ 2 * t₀ + 2, ∀ T ≥ 2 * n, ∀ δ ∈ Icc (0 : ℝ) 1,
  ∀ f : C(ℂ, ℝ), NonnegTest K f → ∀ M ≥ 0, (∀ x, |f x| ≤ M) →
    (∀ᵐ h ∂S01.diskLaw z r, h ∈ ceiling K t₀ b →
      yMass b δ T f h = mass f (goodDensity b n δ T) h + mass f (badDensity b t₀ n δ T) h ∧
      Real.sqrt T * addMass 0 T f h =
        mass f (goodSHDensity b n T) h + mass f (badSHDensity b t₀ n T) h) ∧
    (0 ≤ ∫ h, mass f (badDensity b t₀ n δ T) h ∂S01.diskLaw z r) ∧
    (∫ h, mass f (badDensity b t₀ n δ T) h ∂S01.diskLaw z r) ≤ C * M * n ^ (-1 / 8 : ℝ) ∧
    (0 ≤ ∫ h, mass f (badSHDensity b t₀ n T) h ∂S01.diskLaw z r) ∧
    (∫ h, mass f (badSHDensity b t₀ n T) h ∂S01.diskLaw z r) ≤
      C * M * (n ^ (-1 / 8 : ℝ) + T ^ (-1 / 8 : ℝ))

/-- E repair: uniform killed additive estimate closes the fixed-b comparison.
from: A2, B4_Survival; Gaussian expectation of exp(γB_t₀)(rho_t₀)^+.
This bound is for the killed mass, not the unrestricted additive expectation. -/
def D3_KilledAdditive : Prop :=
  ∀ (z : ℂ) (r : ℝ) (K : Set ℂ) (t₀ : ℝ), Admissible z r K t₀ →
  ∀ b > 0, ∃ C > 0, ∀ T ≥ 2 * t₀ + 2, ∀ δ ∈ Icc (0 : ℝ) 1,
  ∀ f : C(ℂ, ℝ), NonnegTest K f → ∀ M ≥ 0, (∀ x, |f x| ≤ M) →
    (∫ h, mass f (fun h x => if aliveEvent b t₀ T h x then
      exponential (2 - δ) T h x else 0) h ∂S01.diskLaw z r) ≤
        C * M * (δ + 1 / Real.sqrt (T - t₀))

/-- E fixed-δ step: the remainder vanishes in mean after killing, not unconditionally.
from: B5_ExponentialRemainder, A2 and Gaussian domination. -/
def D4_SubcriticalRemainder : Prop :=
  ∀ (z : ℂ) (r : ℝ) (K : Set ℂ) (t₀ : ℝ), Admissible z r K t₀ →
  ∀ b > 0, ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ f : C(ℂ, ℝ), NonnegTest K f →
    Tendsto (fun T => ∫ h, mass f (fun h x => if aliveEvent b t₀ T h x then
      exponential (2 - δ) T h x * Real.exp (-2 * δ * deficit b h x T) else 0) h
        ∂S01.diskLaw z r) atTop (𝓝 0)

end CriticalFK.S31
