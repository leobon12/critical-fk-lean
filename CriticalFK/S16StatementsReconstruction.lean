import CriticalFK.S16DefsLocalReaders
import CriticalFK.S10DefsPalm
import Mathlib.Probability.Independence.Basic

/-! Field reconstruction, pp.150–151. All statements are propositions. Measures
are unnormalized, and the imaginary target is S10's single periodic quotient. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S16

/-- L8.6, pp.150–151. Unnormalized critical area reconstructs the actual real
field; signed colored walls reconstruct J modulo 4λ. Both forward maps are
measurable. No absolute real lift of J is claimed.
from: U8.6a, U8.6b, U8.6c, U8.6d, P6.1, L2.2, L2.7, L2.8, P2.9, U8.7a. -/
def L8_6 : Prop :=
  (∀ (P : Measure ST2.HMinusOne) [IsProbabilityMeasure P]
    (μ : ST2.HMinusOne → Measure ℂ), GlobalReaderInput P μ →
      Measurable μ ∧ HasReader P μ id) ∧
  (∀ p : Bool, Measurable (S10.walls p) ∧
    HasReader S10.auxiliaryLaw (S10.walls p) id)

/-- U8.6a, pp.150–151. Scalar zoom minus the circle average has the fixed
pure-log law; separated zooms decorrelate jointly. Critical mass scales with
η^4 exp(2 h_η), giving exactly the printed logarithmic identity.
from: L2.2, P2.9, X-Gaussian.
The bounded Borel product-test formulation includes the Lusin upgrade needed
later, with fixed marginals, rather than assuming chaos is continuous. -/
def U8_6a : Prop :=
  let Q := S01.wholePlaneLaw
  let R := Q.map (restrictField unitWindow)
  (∀ x η, 0 < η → ‖x‖ + η < 1 →
    Measurable (fun h : PlaneField => zoomReader h η x) ∧
    Q.map (fun h => zoomReader h η x) = R ∧
    ∀ᵐ h ∂ Q,
      0 < unitMass (zoomReader h η x) ∧
      0 < S01.criticalChaos h (Metric.ball x (η/4)) ∧
      S01.criticalChaos h (Metric.ball x (η/4)) < ∞ ∧
      (S01.criticalChaos h (Metric.ball x (η/4))).toReal =
        η^4 * Real.exp (2 * quantumCircle h x η) * unitMass (zoomReader h η x) ∧
      (1/2 : ℝ) * Real.log ((S01.criticalChaos h (Metric.ball x (η/4))).toReal) +
        2 * Real.log (1/η) = quantumCircle h x η +
          (1/2 : ℝ) * Real.log (unitMass (zoomReader h η x))) ∧
  (∀ x y : ℂ, ‖x‖ < 1 → ‖y‖ < 1 → x ≠ y →
    ∀ u v : Fld unitWindow → ℝ, Measurable u → Measurable v →
      Bornology.IsBounded (range u) → Bornology.IsBounded (range v) →
      Tendsto (fun η => ∫ h, u (zoomReader h η x) * v (zoomReader h η y) ∂ Q)
        (𝓝[>] (0 : ℝ)) (𝓝 ((∫ h, u h ∂ R) * ∫ h, v h ∂ R)))

/-- U8.6b, p.151. The pure-log mass has a positive fractional moment and
exponentially controlled log tails, hence every finite log moment.
from: L2.4, L2.2, U8.6a, U8.6lower, X-Gaussian.
Repair: no finite first critical-mass moment is asserted. -/
def U8_6b : Prop :=
  let R := S01.wholePlaneLaw.map (restrictField unitWindow)
  (∀ᵐ h ∂ R, 0 < unitMass h) ∧
  (∃ s : ℝ, 0 < s ∧ s < 1 ∧ Integrable (fun h => (unitMass h)^s) R) ∧
  (∃ s c C c₀ p₀ m₀ : ℝ, 0 < s ∧ 0 < c ∧ 0 < C ∧ 0 < c₀ ∧
    0 < p₀ ∧ p₀ ≤ 1 ∧ ∃ N : ℝ → ℕ, ∀ m ≥ m₀,
      c₀ * Real.exp (2*c*m) ≤ N m ∧
      R {h | m < Real.log (unitMass h)} ≤ ENNReal.ofReal (C * Real.exp (-s*m)) ∧
      R {h | Real.log (unitMass h) < -m} ≤
        ENNReal.ofReal (C * Real.exp (-c*m) + (1-p₀)^(N m))) ∧
  ∀ k : ℕ, Integrable (fun h => |Real.log (unitMass h)|^k) R

/-- U8.6pack, p.151. Disjoint inner balls yield independent Dirichlet masses,
a harmonic good event and a simultaneous maximum lower bound.
from: L2.2, P2.9, X-Gaussian.
Repair: the fixed radius-comparison factor C₁ is retained. -/
def U8_6pack : Prop :=
  let R := S01.wholePlaneLaw.map (restrictField unitWindow)
  ∃ C₀ c₀ C₁ : ℝ, 0 < C₀ ∧ 0 < c₀ ∧ 0 < C₁ ∧
    ∀ c : ℝ, 0 < c → (4+2*C₀)*c < 1 →
      ∃ C m₀ : ℝ, 0 < C ∧ ∃ (N : ℝ → ℕ)
        (Z : (m : ℝ) → Fin (N m) → Fld unitWindow → ℝ)
        (H : ℝ → Set (Fld unitWindow)), ∀ m ≥ m₀,
        c₀ * Real.exp (2*c*m) ≤ N m ∧ MeasurableSet (H m) ∧
        R (H m)ᶜ ≤ ENNReal.ofReal (C * Real.exp (-c*m)) ∧
        (∀ j, Measurable (Z m j) ∧
          R.map (Z m j) = (gffLaw unitWindow (fun _ => 0)).map unitMass) ∧
        iIndepFun (Z m) R ∧
        ∀ᵐ h ∂ R.restrict (H m), ∀ j,
          C₁ * Real.exp (-(4+2*C₀)*c*m) * Z m j h ≤ unitMass h

/-- U8.6lower, p.151. Fixed-threshold independence plus the good-event bound
gives the lower log tail. This elementary probability lemma remains general;
the harmonic event need not be independent of the masses.
from: U8.6pack. -/
def U8_6lower : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n : ℕ) (M : Ω → ℝ) (Z : Fin n → Ω → ℝ) (H : Set Ω)
    (z₀ p₀ a b m : ℝ), Measurable M → (∀ j, Measurable (Z j)) →
    MeasurableSet H → (∀ᵐ ω ∂ P, 0 < M ω) →
    0 < z₀ → 0 < p₀ → p₀ ≤ 1 → 0 < a → 0 ≤ b →
    Real.exp (-m) ≤ a*z₀ → P Hᶜ ≤ ENNReal.ofReal b →
    iIndepFun Z P → (∀ j, P {ω | z₀ ≤ Z j ω} = ENNReal.ofReal p₀) →
    (∀ᵐ ω ∂ P.restrict H, ∀ j, a * Z j ω ≤ M ω) →
    P {ω | Real.log (M ω) < -m} ≤ ENNReal.ofReal (b + (1-p₀)^n)

/-- U8.6c, p.151. Centered ball masses converge on every smooth inset test in
L²; one deterministic subsequence on a countable determining family gives a
measurable reader. The final clause transfers the same actual-height identity
by local absolute continuity, including additive constants.
from: U8.6a, U8.6b, X-BSS (strategy only), X-Vihko (critical endpoint), X-Gaussian. -/
def U8_6c : Prop :=
  let Q := S01.wholePlaneLaw
  let R := Q.map (restrictField unitWindow)
  let m₀ := massCenter R unitMass
  (∀ φ : Test (win (Metric.ball (0 : ℂ) (1/2))),
    Tendsto (fun η => ∫ h,
      |testedLogBallReader (S01.criticalChaos h) m₀ η φ -
        (restrictField (win (Metric.ball (0 : ℂ) (1/2))) h) φ|^2 ∂ Q)
      (𝓝[>] (0 : ℝ)) (𝓝 0)) ∧
  (∃ (η : ℕ → ℝ) (φ : ℕ → Test (win (Metric.ball (0 : ℂ) (1/2)))),
    (∀ k, 0 < η k) ∧ Tendsto η atTop (𝓝 0) ∧
    (∀ h g : Fld (win (Metric.ball (0 : ℂ) (1/2))),
      (∀ j, h (φ j) = g (φ j)) → h = g) ∧
    ∀ᵐ h ∂ Q, ∀ j, Tendsto
      (fun k => testedLogBallReader (S01.criticalChaos h) m₀ (η k) (φ j))
      atTop (𝓝 ((restrictField (win (Metric.ball (0 : ℂ) (1/2))) h) (φ j)))) ∧
  (∀ (U : Window) (P : Measure (Fld U)) [IsProbabilityMeasure P],
    S01.LocalAC U P → Measurable (S01.criticalChaos (U := U)) ∧
      HasReader P S01.criticalChaos id)

/-- U8.6d, p.151. An H^{-1} distribution cannot be supported on finitely many
planar points. Local readers therefore glue even when the ends are not known
from the area. Signed-wall reconstruction uses the same common period as S10.
from: U8.6c, L2.7, L2.8, P2.9, P6.1, X-PointSupport, X-SignedCLE.
Repair: no claim is made for H^{-s} with s>1. -/
def U8_6d : Prop :=
  (∀ (E : Set ℂ) (H K : ST2.HMinusOne), E.Finite → AgreeOff E H K → H = K) ∧
  (∀ (P : Measure ST2.HMinusOne) [IsProbabilityMeasure P]
    (μ : ST2.HMinusOne → Measure ℂ), GlobalReaderInput P μ →
      Measurable μ ∧ HasReader P μ id) ∧
  (∀ p : Bool, Measurable (S10.walls p) ∧ HasReader S10.auxiliaryLaw (S10.walls p) id)

end CriticalFK.S16
