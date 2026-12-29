import CriticalFK.ST2Subcritical
import MoT.S03F1Def

/-! S01, pp.11–13. Distribution spaces and their pairing sigma algebras are the
library's `Fld U`. All selections are total; none assumes convergence. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S01

def pin {U : Window} (ρ : Test U) (h : Fld U) : Fld U := shift h (-(h ρ))

def wholePlaneLaw : Measure PlaneField :=
  MoT.gaussField ⊤ (MoT.S03F1.pinKer MoT.S03F1.kerC MoT.S03F1.circ)

def pinnedReference (U : Window) (ρ : Test U) : Measure (Fld U) :=
  wholePlaneLaw.map (fun h => pin ρ (restrictField U h))

/-- A common pin for a restriction; separate marginal assertions do not imply joint AC. -/
def PinnedAC {U : Window} (P : Measure (Fld U)) (V : Window) (ρ : Test V) : Prop :=
  V ≤ U ∧ (∫ z : ℂ, ρ z) = 1 ∧
    (P.map (fun h => pin ρ (restrictField V h))) ≪ pinnedReference V ρ

/-- D2.1, countable-cover formulation, including measurability of the restriction maps. -/
def LocalAC (U : Window) (P : Measure (Fld U)) : Prop :=
  ∃ (V : ℕ → Window) (ρ : ∀ n, Test (V n)),
    points U = ⋃ n, points (V n) ∧
    ∀ n, (points (V n)).Nonempty → PinnedAC P (V n) (ρ n) ∧
      Measurable (fun h : Fld U => pin (ρ n) (restrictField (V n) h))

def jointPin {n : ℕ} {U : Window} (V : Fin n → Window)
    (ρ : ∀ i, Test (V i)) (h : Fld U) : ∀ i, Fld (V i) :=
  fun i => pin (ρ i) (restrictField (V i) h)

def JointAC {U : Window} (P : Measure (Fld U)) {n : ℕ}
    (V : Fin n → Window) (ρ : ∀ i, Test (V i)) : Prop :=
  (∀ i, V i ≤ U ∧ (∫ z : ℂ, ρ i z) = 1) ∧
    (P.map (jointPin V ρ)) ≪ (wholePlaneLaw.map (jointPin V ρ))

def TestIn (U : Window) (φ : C(ℂ, ℝ)) : Prop :=
  HasCompactSupport φ ∧ tsupport φ ⊆ points U

def LocalMeasure (U : Window) (μ : Measure ℂ) : Prop :=
  μ (points U)ᶜ = 0 ∧ ∀ K : Set ℂ, IsCompact K → K ⊆ points U → μ K < ⊤

def GoodChaos (U : Window) (μ : Measure ℂ) : Prop :=
  LocalMeasure U μ ∧ (∀ z, μ {z} = 0) ∧
    ∀ V : Set ℂ, IsOpen V → V ⊆ points U → V.Nonempty → 0 < μ V

/-- The factor 2 is the APS/derivative normalization. The endpoint is never used. -/
def normalizedChaos (γ : ℝ) {U : Window} (h : Fld U) : Measure ℂ :=
  (ENNReal.ofReal (2 * (2 - γ)))⁻¹ • MoT.qArea γ h

def nearParameter (n : ℕ) : ℝ := 2 - 1 / ((n : ℝ) + 2)

def ChaosSequenceLimit {U : Window} (a : ℕ → ℕ) (h : Fld U)
    (μ : Measure ℂ) : Prop :=
  LocalMeasure U μ ∧ ∀ φ : C(ℂ, ℝ), TestIn U φ →
    Tendsto (fun n => ∫ z, φ z ∂normalizedChaos (nearParameter (a n)) h)
      atTop (𝓝 (∫ z, φ z ∂μ))

/-- A single deterministic subsequence is selected under the fixed whole-plane reference.
Its existence and transfer to every locally AC law are separate statements. -/
def ReferenceSubsequence (a : ℕ → ℕ) : Prop :=
  StrictMono a ∧ ∀ᵐ h ∂wholePlaneLaw, ∃ μ, ChaosSequenceLimit a h μ

def chaosSubsequence : ℕ → ℕ :=
  if h : ∃ a, ReferenceSubsequence a then h.choose else id

/-- Positive critical derivative chaos, chosen by a positive near-critical subsequence.
The full-radius derivative identification is a theorem, not part of this definition. -/
def criticalChaos {U : Window} (h : Fld U) : Measure ℂ :=
  if H : ∃ μ, ChaosSequenceLimit chaosSubsequence h μ then H.choose else 0

def LocalWeakInProbability {Ω : Type} [MeasurableSpace Ω]
    {ι : Type} (P : Measure Ω) (l : Filter ι) (U : Window)
    (m : ι → Ω → Measure ℂ) (μ : Ω → Measure ℂ) : Prop :=
  ∀ φ : C(ℂ, ℝ), TestIn U φ →
    (∀ i, AEMeasurable (fun ω => ∫ z, φ z ∂m i ω) P) ∧
    AEMeasurable (fun ω => ∫ z, φ z ∂μ ω) P ∧
    TendstoInMeasure P (fun i ω => ∫ z, φ z ∂m i ω) l
      (fun ω => ∫ z, φ z ∂μ ω)

/-- Signed tested approximant, using the library's total circle-average version.
This is an integral, not a positive measure or a new global signed-measure object. -/
def derivativePair {U : Window} (h : Fld U) (ε : ℝ) (φ : ℂ → ℝ) : ℝ :=
  ∫ z, φ z * (2 * Real.log (1 / ε) - quantumCircle h z ε) *
    ε ^ 2 * Real.exp (2 * quantumCircle h z ε)

def additivePair {U : Window} (h : Fld U) (ε : ℝ) (φ : ℂ → ℝ) : ℝ :=
  ∫ z, φ z * ε ^ 2 * Real.exp (2 * quantumCircle h z ε)

def DerivativeLimit (U : Window) (P : Measure (Fld U)) : Prop :=
  ∀ φ : C(ℂ, ℝ), TestIn U φ →
    (∀ ε > 0, AEMeasurable (fun h => derivativePair h ε φ) P) ∧
    (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ h ∂P, Integrable
      (fun z => φ z * (2 * Real.log (1 / ε) - quantumCircle h z ε) *
        ε ^ 2 * Real.exp (2 * quantumCircle h z ε)) volume) ∧
    TendstoInMeasure P (fun ε h => derivativePair h ε φ) (𝓝[>] (0 : ℝ))
      (fun h => ∫ z, φ z ∂criticalChaos h)

def CriticalLimits (U : Window) (P : Measure (Fld U)) : Prop :=
  Measurable (criticalChaos (U := U)) ∧
  (∀ᵐ h ∂P, GoodChaos U (criticalChaos h)) ∧
  LocalWeakInProbability P (𝓝[<] (2 : ℝ)) U
    (fun γ h => normalizedChaos γ h) criticalChaos ∧
  DerivativeLimit U P ∧
  ∀ φ : C(ℂ, ℝ), TestIn U φ →
    TendstoInMeasure P (fun ε h => Real.sqrt (Real.log (1 / ε)) * additivePair h ε φ)
      (𝓝[>] (0 : ℝ)) (fun h => Real.sqrt (2 / Real.pi) * ∫ z, φ z ∂criticalChaos h) ∧
    TendstoInMeasure P (fun ε h => additivePair h ε φ) (𝓝[>] (0 : ℝ)) (fun _ => 0)

example {U : Window} (ρ : Test U) (h : Fld U) : pin ρ h = shift h (-(h ρ)) := rfl
example {U : Window} (h : Fld U) :
    normalizedChaos 1 h = (ENNReal.ofReal 2)⁻¹ • MoT.qArea 1 h := by
  norm_num [normalizedChaos]
example : nearParameter 0 = 3 / 2 := by norm_num [nearParameter]
example {U : Window} (h : Fld U) (ε : ℝ) : derivativePair h ε (fun _ => 0) = 0 := by
  simp [derivativePair]
example {U : Window} (h : Fld U)
    (H : ¬∃ μ, ChaosSequenceLimit chaosSubsequence h μ) : criticalChaos h = 0 := by
  simp [criticalChaos, H]

end CriticalFK.S01
