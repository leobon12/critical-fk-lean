import CriticalFK.S22DefsShell
import CriticalFK.S21DefsGraph
import MoT.LevBasic
import Mathlib.Probability.Distributions.Cauchy

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators ENNReal NNReal Topology Classical
namespace CriticalFK.S22

/-- E11.15, p.206. Exact rounded windows, core radius four times the next
scale. from: E11.1, L11.4. This also specifies the forward-origin convention. -/
def E11_15 : Prop :=
  ∀ (s : S21.Scales) (x : ℝ) (j : ℕ) (f : Bool) (q : ℤ),
    (q ∈ testWindow x (s.r j) f ↔
      x-s.r j ≤ (q : ℝ) ∧ (q : ℝ) ≤ x+s.r j ∧ (f = true → 0 ≤ q)) ∧
    (q ∈ innerCore x (s.r (j+1)) f ↔
      x-4*s.r (j+1) ≤ (q : ℝ) ∧ (q : ℝ) ≤ x+4*s.r (j+1) ∧
        (f = true → 0 ≤ q))

/-- U11.5a, pp.206–207. Full-leaf regularity gives laminar windows and keeps
every forced move and middle chunk in a core or outside the window.
from: E11.15, L11.4, U11.4a, L11.3. One center per block/level is explicit. -/
def U11_5a_pair : Prop :=
  ∀ (n : ℕ) (F : S21.Leaves n) (s : S21.Scales), 64 ≤ s.R →
  ∀ (j h : ℕ) (e f : Fin n),
    F.RegularCenter (s.r j) s.R j e → F.RegularCenter (s.r h) s.R h f →
    32 ≤ s.r (j+1) → 32 ≤ s.r (h+1) →
    (j = h → F.node (s.r j) e ≠ F.node (s.r j) f) →
    (Disjoint (testWindow (F.time e) (s.r j)) (testWindow (F.time f) (s.r h)) ∨
      testWindow (F.time e) (s.r j) ⊆ innerCore (F.time f) (s.r (h+1)) ∨
      testWindow (F.time f) (s.r h) ⊆ innerCore (F.time e) (s.r (j+1))) ∧
    (∀ (a : Fin n) (q : ℤ), |q-F.time a| ≤ 1 →
      q ∈ testWindow (F.time e) (s.r j) → q ∈ innerCore (F.time e) (s.r (j+1))) ∧
    (∀ a b : Fin n, F.time a < F.time b →
      (∀ c, ¬ (F.time a < F.time c ∧ F.time c < F.time b)) →
      ¬ Disjoint (middleChunk (F.time a) (F.time b)) (testWindow (F.time e) (s.r j)) →
      middleChunk (F.time a) (F.time b) ⊆ innerCore (F.time e) (s.r (j+1)))

/-- Single-window geometry, p.206. from: L11.4, U11.4a, L11.3. No second
selected window is required, including at the terminal level. -/
def SingleWindowGeometry : Prop :=
  ∀ (n : ℕ) (F : S21.Leaves n) (s : S21.Scales) (j : ℕ) (e : Fin n),
    64 ≤ s.R → 32 ≤ s.r (j+1) → F.RegularCenter (s.r j) s.R j e →
    (∀ (a : Fin n) (q : ℤ), |q-F.time a| ≤ 1 →
      q ∈ testWindow (F.time e) (s.r j) → q ∈ innerCore (F.time e) (s.r (j+1))) ∧
    (∀ a b : Fin n, F.time a < F.time b →
      (∀ c, ¬ (F.time a < F.time c ∧ F.time c < F.time b)) →
      ¬ Disjoint (middleChunk (F.time a) (F.time b)) (testWindow (F.time e) (s.r j)) →
      middleChunk (F.time a) (F.time b) ⊆ innerCore (F.time e) (s.r (j+1)))

/-- U11.5a, pp.206–207. Laminarity and the individual-window exclusion
property. from: U11_5a_pair, SingleWindowGeometry. -/
def U11_5a : Prop := U11_5a_pair ∧ SingleWindowGeometry

/-- E11.17, p.207. Wiener–Hopf at an independent rate-one exponential time,
including absolute convergence and measurable supremum. from: X-BertoinWH.
The source locator is unverified; this is an obligation for a two-sided-jump,
index-one process, not an imported subcritical stable theorem. -/
def E11_17 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω), IsProbabilityMeasure μ →
  ∀ (X : ℝ≥0 → Ω → ℝ) (c : ℝ≥0), 0 < c → MoT.Lev.IsLevy X μ →
    (∀ t, μ.map (X t) = cauchyMeasure 0 (c*t)) →
  ∀ e : Ω → ℝ≥0, Measurable e →
    IndepFun e (fun ω t => X t ω) μ →
    μ.map (fun ω => (e ω : ℝ)) =
      volume.withDensity (fun t : ℝ => if 0 ≤ t then ENNReal.ofReal (Real.exp (-t)) else 0) →
  ∀ a : ℝ, 0 < a →
    AEMeasurable (fun ω => pathSupremum (fun t => X t ω) (e ω)) μ ∧
    IntegrableOn (fun t : ℝ => Real.exp (-t) / t *
      ∫ ω, (if 0 < X (Real.toNNReal t) ω then
        Real.exp (-a * X (Real.toNNReal t) ω)-1 else 0) ∂μ) (Ioi 0) ∧
    Real.log (∫ ω, Real.exp (-a * pathSupremum (fun t => X t ω) (e ω)) ∂μ) =
      ∫ t in Ioi (0 : ℝ), Real.exp (-t) / t *
        ∫ ω, (if 0 < X (Real.toNNReal t) ω then
          Real.exp (-a * X (Real.toNNReal t) ω)-1 else 0) ∂μ

/-- U11.5b, p.207. Cauchy survival, at all positive times, with a constant
depending only on the fixed positive Cauchy scale and lambda<1/2. from: E11.17. -/
def U11_5b : Prop :=
  ∀ (lambda : ℝ) (c : ℝ≥0), 0 < lambda → lambda < 1/2 → 0 < c →
  ∃ C : ℝ, 0 < C ∧
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω), IsProbabilityMeasure μ →
  ∀ X : ℝ≥0 → Ω → ℝ, MoT.Lev.IsLevy X μ →
    (∀ t, μ.map (X t) = cauchyMeasure 0 (c*t)) →
  ∀ (T : ℝ≥0) (u : ℝ), 0 < T → 0 < u →
    μ {ω | pathSurvives (fun t => X t ω) T u} ≤
      ENNReal.ofReal (C * min 1 ((u / T)^lambda))

/-- U11.5c, p.207. Survival jointly with a large maximum and its fractional
moment. from: U11.5b; X-LevyMax. Independence is used only across deterministic
disjoint time intervals, not between survival and the same interval's maximum. -/
def U11_5c : Prop :=
  ∀ (lambda θ C₀ : ℝ) (c : ℝ≥0), 0 < lambda → lambda < 1/2 → 0 < θ → θ < 1 →
    0 < C₀ → 0 < c → ∃ C : ℝ, 0 < C ∧
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω), IsProbabilityMeasure μ →
  ∀ X : ℝ≥0 → Ω → ℝ, MoT.Lev.IsLevy X μ →
    (∀ t, μ.map (X t) = cauchyMeasure 0 (c*t)) →
  ∀ u : ℝ, 0 < u → u ≤ C₀ →
    (∀ z : ℝ, 1 ≤ z →
      μ {ω | pathSurvives (fun t => X t ω) 1 u ∧
        z < pathMaximum (fun t => X t ω) 1} ≤ ENNReal.ofReal (C*u^lambda/z)) ∧
    (∫⁻ ω in {ω | pathSurvives (fun t => X t ω) 1 u},
      ENNReal.ofReal (1 + (pathMaximum (fun t => X t ω) 1)^θ) ∂μ) ≤
        ENNReal.ofReal (C*u^lambda)

/-- E11.16, p.207. Raw finite shell integral, uniform over non-shell inputs.
from: L11.11. Distinct direction/coordinate labels, positive logarithmic scales,
and the order ∀R ∃threshold are explicit. Conditioning is represented by each
fixed nonnegative D; integrate this bound against any outside-data law. -/
def E11_16 : Prop :=
  ∀ lambda θ A c₁ c₂ : ℝ, 0 < lambda → lambda < 1/2 → 2*lambda < θ → θ < 1 →
    0 < A → 0 < c₁ → c₁ ≤ c₂ →
  ∃ C : ℝ, 0 < C ∧ ∃ R₀ : ℕ, 64 ≤ R₀ ∧
  ∀ R : ℕ, R₀ ≤ R → ∃ T₀ : ℝ, (R : ℝ)^2 ≤ T₀ ∧
  ∀ (T D : ℝ) (n : Fin 2 → ℕ) (bits : Finset (Fin 2 × Fin 2))
    (sign : Fin 2 → ℤ), T₀ ≤ T → 0 ≤ D →
    (∀ d, c₁*T ≤ n d ∧ (n d : ℝ) ≤ c₂*T) →
    (∀ d, sign d = 1 ∨ sign d = -1) → bits.card ∈ ({1,2} : Finset ℕ) →
    let P := (2 / Real.pi^2) * T * Real.log T
    let Pnext := (2 / Real.pi^2) * (T/R) * Real.log (T/R)
    shellMoment n bits sign θ D P (D+A*Pnext) ≤
      ENNReal.ofReal (C * (R : ℝ)^(-lambda*bits.card)) * momentWeight θ D Pnext

/-- Singularity alternative in L11.11, p.208. from: E5.1, X-MaxBernstein. -/
def SingularShellBound : Prop :=
  ∀ θ c₁ c₂ a : ℝ, 0 < θ → θ < 1 → 0 < c₁ → c₁ ≤ c₂ → 0 < a →
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℕ, 64 ≤ R → ∃ T₀ : ℝ, (R : ℝ)^2 ≤ T₀ ∧
    ∀ (T D : ℝ) (n : Fin 2 → ℕ), T₀ ≤ T →
      (∀ d, c₁*T ≤ n d ∧ (n d : ℝ) ≤ c₂*T) →
      let P := (2/Real.pi^2)*T*Real.log T
      let Pnext := (2/Real.pi^2)*(T/R)*Real.log (T/R)
      a*P ≤ D →
      shellIntegral n (fun w => momentWeight θ (D+shellOscillation n w) P) ≤
        ENNReal.ofReal (C * (R : ℝ)^(-θ)) * momentWeight θ D Pnext

/-- Larger fractional moments, p.208. from: E5.1, X-MaxBernstein. Taking
theta<alpha<1 supplies uniform integrability of the theta powers. -/
def ShellLargerMoment : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 → ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 2 ≤ n₀ ∧
    ∀ n : ℕ, n₀ ≤ n →
      (∑' w : Fin n → ℤ, F10.wordWeight F10.rawWeight w *
        ENNReal.ofReal ((F10.oscillation w / F10.chunkScale n)^α)) ≤ ENNReal.ofReal C

/-- L11.11, pp.207–208. Survival, singularities, and the larger moment
required for uniform integrability. from: E11.16, SingularShellBound,
ShellLargerMoment. No bounded-theta-moment shortcut is used. -/
def L11_11 : Prop := E11_16 ∧ SingularShellBound ∧ ShellLargerMoment

end CriticalFK.S22
