import CriticalFK.S16DefsConformal
import CriticalFK.S09DefsComparison
import CriticalFK.ST3Loops
import CriticalFK.S16StatementsTransfer

/-! Pages 148–150. Proposition contracts, not assumed theorems.
`ConformalInput` is the explicit general density/germ interface when the owner's
true-extraction adapter is unavailable. The maps are the actual φₙ ∘ ψₙ⁻¹ in
that application. No S16 conclusion is a field of that interface. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S16

/-- C8.4, pp.147–148. Raw density budgets give positive through-EL uniformly in
location/radius; each fixed strict ring has its own eventual index.
from: P8.1, P8.3, T7.17, P7.19, L7.21, L7.27, X-EL.
Repair: a common constant is supplied by the common density budget, not countability. -/
def C8_4 : Prop :=
  ∀ f : ℕ → ST2.Sphere ≃ₜ ST2.Sphere, DensityBudgets f → RingBudgets f

/-- Joint coordinate transfer, including all loop occurrences and whole flags.
The input sequences are already coupled; all three conclusions hold together. -/
def CoordinateTransfer (f : ℕ → ST2.Sphere ≃ₜ ST2.Sphere)
    (m : ST2.Sphere ≃ₜ ST2.Sphere) : Prop :=
  (∀ (μ : ℕ → Measure ST2.Sphere) (ν : Measure ST2.Sphere)
    (Γ : ℕ → ST3.LoopCollection) (Λ : ST3.LoopCollection)
    (flags : ℕ → ℕ → Set ST2.Sphere),
    S09.FiniteWeakly μ ν → Tendsto Γ atTop (𝓝 Λ) →
    (∀ ε > 0, ∀ᶠ n in atTop, ∀ j, ∀ x ∈ flags n j, ∀ y ∈ flags n j, dist x y < ε) →
    S09.FiniteWeakly (fun n => (μ n).map (f n)) (ν.map m) ∧
    Tendsto (fun n => ST3.mapCollection (f n) (Γ n)) atTop (𝓝 (ST3.mapCollection m Λ)) ∧
    (∀ ε > 0, ∀ᶠ n in atTop, ∀ j, ∀ x ∈ flags n j, ∀ y ∈ flags n j,
      dist (f n x) (f n y) < ε)) ∧ MarkedCoordinateTransfer f m

/-- P8.5, pp.148–150. Three-mark actual uniformizations converge uniformly to
prescribed conformal coordinates, jointly with area, all nested loops and mesh.
Fresh area marks enter through the source-mark coupling in U8.7a.
from: U8.5a, U8.5b, U8.5H, U8.5c, U8.5d, U8.5e; C8.4, P5.16–P5.18, E3.1.
Repair: the intrinsic joint rectangle germ, not field-law symmetry alone, is used. -/
def P8_5 : Prop :=
  (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (f : Ω → ℕ → ST2.Sphere ≃ₜ ST2.Sphere)
    (a : Ω → ℕ → Fin 3 → ST2.Sphere) (b : Ω → Fin 3 → ST2.Sphere),
    ConformalInput P f a b → ∀ᵐ ω ∂P,
      TendstoUniformly (fun n => f ω n) (prescribedNormalization (b ω)) atTop ∧
      TendstoUniformly (fun n => (f ω n).symm)
        (prescribedNormalization (b ω)).symm atTop ∧
      CoordinateTransfer (f ω) (prescribedNormalization (b ω))) ∧
  WeightedJointTransfer ∧ SurfaceDecorationTransfer

/-- U8.5a, pp.148–149. Ring budgets give asymptotic equicontinuity and every
subsequence has a uniformly converging further subsequence with homeomorphic limit.
from: C8.4, P5.16, P5.17, X-EL, X-Topology.
Repair: arcs are constructed in neighborhoods of fibers, never inside a continuum. -/
def U8_5a : Prop :=
  ∀ (f : ℕ → ST2.Sphere ≃ₜ ST2.Sphere)
    (a : ℕ → Fin 3 → ST2.Sphere) (b : Fin 3 → ST2.Sphere),
    DensityBudgets f → Function.Injective b →
    (∀ i, Tendsto (fun n => a n i) atTop (𝓝 (b i))) →
    (∀ n i, f n (a n i) = ST2.standardMarks i) →
    (∀ ε > 0, ∃ δ > 0, ∀ᶠ n in atTop, ∀ x y,
      dist x y < δ → dist (f n x) (f n y) < ε) ∧
    (∀ r : ℕ → ℕ, StrictMono r → ∃ s : ℕ → ℕ, StrictMono s ∧
      ∃ g : ST2.Sphere ≃ₜ ST2.Sphere,
        TendstoUniformly (fun n => f (r (s n))) g atTop) ∧
    (∀ r : ℕ → ℕ, StrictMono r → ∀ g : C(ST2.Sphere, ST2.Sphere),
      TendstoUniformly (fun n => f (r n)) g atTop →
      Function.Surjective g ∧ (∀ y, IsPreconnected (g ⁻¹' {y})) ∧ Function.Injective g)

/-- U8.5b, p.149. A homeomorphic limit has locally bounded eccentricity, weak
L² derivatives and positive Jacobian in every ordinary source/target chart.
from: U8.5a, C8.4, X-Cristea, X-AIM, X-EL. -/
def U8_5b : Prop :=
  ∀ (f : ℕ → ST2.Sphere ≃ₜ ST2.Sphere) (g : ST2.Sphere ≃ₜ ST2.Sphere),
    DensityBudgets f → (∀ n, PositiveOrientation (f n)) →
    TendstoUniformly (fun n => f n) g atTop →
    ∀ U : Window, IsCompact (closure (points U)) →
      (∀ z ∈ closure (points U), g (pt z) ≠ pole) →
      (∃ K : ℝ≥0∞, K < ∞ ∧ HasQuarterBound (planarVersion g) (points U) K) ∧
      W12On U (planarVersion g) ∧
      ∀ᵐ x ∂volume.restrict (points U), DifferentiableAt ℝ (planarVersion g) x ∧
        0 < (differentialMatrix (fderiv ℝ (planarVersion g) x)).det

/-- U8.5H, p.149. Both circle extrema are attained, the outer-circle minimum
is positive for an injective continuous map, and H_(1/4) is measurable and bounded.
from: U8.5b, X-Cristea. This elementary statement stays general. -/
def U8_5H : Prop :=
  (∀ (f : ℂ ≃ₜ ℂ) (x : ℂ) (r : ℝ), 0 < r →
    (∃ y ∈ Metric.sphere x r, outerRadius f x r = ENNReal.ofReal (dist (f y) (f x))) ∧
    (∃ y ∈ Metric.sphere x r, innerRadius f x r = ENNReal.ofReal (dist (f y) (f x))) ∧
    0 < innerRadius f x r ∧ innerRadius f x r < ∞) ∧
  (∀ f : ℂ ≃ₜ ℂ, Measurable (quarterEccentricity f)) ∧
  (∀ (f : ℂ ≃ₜ ℂ) (U : Set ℂ) (K : ℝ≥0∞), K < ∞ →
    HasQuarterBound f U K → ∀ x ∈ U, quarterEccentricity f x ≤ K)

/-- U8.5c, p.149. Strict rectangle readings intrinsically recover AᵀA/|det A|.
Long sheared rectangles have an asymptotic, not an exact finite-length formula.
from: U8.5b, L7.20, X-EL, X-AIM.
Repair: explicit germ measurability and the order radius then aspect ratio. -/
def U8_5c : Prop :=
  (∀ (A : ℂ →L[ℝ] ℂ) (v : ℂ), (differentialMatrix A).det ≠ 0 → ‖v‖ = 1 →
    Tendsto (fun N : ℕ => linearRectangleEL A ((N : ℝ)+1) v /
      ENNReal.ofReal ((N : ℝ)+1)) atTop
      (𝓝 (ENNReal.ofReal (‖A v‖^2 / |(differentialMatrix A).det|)))) ∧
  (∀ (f : ℕ → ST2.Sphere ≃ₜ ST2.Sphere) (g : ST2.Sphere ≃ₜ ST2.Sphere),
    TendstoUniformly (fun n => f n) g atTop → ∀ x : ℂ, g (pt x) ≠ pole →
    DifferentiableAt ℝ (planarVersion g) x →
    (differentialMatrix (fderiv ℝ (planarVersion g) x)).det ≠ 0 →
    tensorReader (rectangleProfile f x) = fieldDistortion (planarVersion g) x) ∧
  (∀ (Ω : Type) (R : Ω → ℕ → ℕ → Fin 4 → ℝ≥0∞),
    @Measurable Ω (Matrix (Fin 2) (Fin 2) ℝ) (rectangleGerm R) inferInstance
      (fun ω => tensorReader (R ω)))

/-- U8.5d, pp.149–150. A deterministic SPD tensor invariant under one quarter
turn is I. Intrinsic rotating germ rigidity identifies every limit, then the
whole sequence and inverses converge to the three-mark Möbius normalization.
from: U8.5a, U8.5b, U8.5c, L8.2, X-AIM, X-Removable. -/
def U8_5d : Prop :=
  (∀ T : Matrix (Fin 2) (Fin 2) ℝ, T.transpose = T → T.det = 1 →
    (∀ v : Fin 2 → ℝ, v ≠ 0 → 0 < ∑ i, v i * (T.mulVec v) i) →
    quarterTurn.transpose * T * quarterTurn = T → T = 1) ∧
  (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (f : Ω → ℕ → ST2.Sphere ≃ₜ ST2.Sphere)
    (a : Ω → ℕ → Fin 3 → ST2.Sphere) (b : Ω → Fin 3 → ST2.Sphere),
    ConformalInput P f a b → ∀ᵐ ω ∂P,
      TendstoUniformly (fun n => f ω n) (prescribedNormalization (b ω)) atTop ∧
      TendstoUniformly (fun n => (f ω n).symm)
        (prescribedNormalization (b ω)).symm atTop)

/-- U8.5e, p.150. Uniform coordinate convergence transfers area, full loops and
mesh jointly. Palm unbiasing is by the exact E3.1 density and its exhaustion.
from: P5.16, P5.17, P5.18, E3.1, X-SphereCLE.
The deterministic transfer is independent of the law; the retained signs,
colors and labels are transported by the same occurrence matching. -/
def U8_5e : Prop :=
  (∀ (f : ℕ → ST2.Sphere ≃ₜ ST2.Sphere) (m : ST2.Sphere ≃ₜ ST2.Sphere),
    TendstoUniformly (fun n => f n) m atTop → CoordinateTransfer f m) ∧
  WeightedJointTransfer ∧ SurfaceDecorationTransfer

end CriticalFK.S16
