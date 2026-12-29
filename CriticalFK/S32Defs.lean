import CriticalFK.S32DefsKernel
import CriticalFK.S04DefsBoundaryDerivative

/-! The reference is the zero-boundary field on a FULL disk with real center.
Only its observation centers and integration measure are one dimensional.
All A1–A3 and B inputs remain the actual S31 propositions. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal Classical
namespace CriticalFK.S32

abbrev criticalExponent : ℝ := Real.sqrt 2
abbrev gapMax : ℝ := criticalExponent / 2
abbrev barrier := S31.barrier
abbrev weight := S31.weight

def criticalFilter : Filter (ℝ × ℝ) := (𝓝[Icc 0 gapMax] (0 : ℝ)) ×ˢ atTop

def edgeInterval (z r : ℝ) : Set ℝ := Ioo (z-r) (z+r)
def circle {U : Window} (h : Fld U) (x s : ℝ) : ℝ := S31.circle h (x : ℂ) s
/-- Same interior margin as S31, with real centers and a real compact. -/
def Admissible (z r : ℝ) (K : Set ℝ) (t₀ : ℝ) : Prop :=
  0 < r ∧ IsCompact K ∧ K ⊆ edgeInterval z r ∧ 1 ≤ t₀ ∧
    ∀ x ∈ K, Metric.closedBall (x : ℂ) (2 * Real.exp (-t₀)) ⊆ Metric.ball (z : ℂ) r

def NonnegTest (K : Set ℝ) (f : C(ℝ, ℝ)) : Prop :=
  tsupport f ⊆ K ∧ ∀ x, 0 ≤ f x

abbrev deficit {U : Window} := Kernel.deficit (@circle U) criticalExponent
abbrev exponential {U : Window} := Kernel.exponential (@circle U)
abbrev goodEvent {U : Window} := Kernel.goodEvent (@circle U) criticalExponent
abbrev aliveEvent {U : Window} := Kernel.aliveEvent (@circle U) criticalExponent
abbrev ceiling {U : Window} := Kernel.ceiling (@circle U) criticalExponent
abbrev goodDensity {U : Window} := Kernel.goodDensity (@circle U) criticalExponent
abbrev goodSHDensity {U : Window} := Kernel.goodSHDensity (@circle U) criticalExponent
abbrev density {U : Window} := Kernel.density (@circle U) criticalExponent
abbrev badDensity {U : Window} := Kernel.badDensity (@circle U) criticalExponent
abbrev badSHDensity {U : Window} := Kernel.badSHDensity (@circle U) criticalExponent
abbrev truncatedDensity {U : Window} := Kernel.truncatedDensity (@circle U) criticalExponent
abbrev mass {U : Window} := @Kernel.mass (Fld U) ℝ _ volume
abbrev yMass {U : Window} := Kernel.yMass (@circle U) criticalExponent volume
abbrev addMass {U : Window} := Kernel.addMass (@circle U) criticalExponent volume
abbrev derivMass {U : Window} := Kernel.derivMass (@circle U) criticalExponent volume
abbrev phi := Kernel.phi criticalExponent
abbrev phiSH := Kernel.phiSH criticalExponent
abbrev phiInf := Kernel.phiInf criticalExponent
abbrev pairVolume := @Kernel.pairVolume ℝ _ volume

def KindOK (k : Option ℝ) : Prop := ∀ δ, k = some δ → δ ∈ Icc (0 : ℝ) gapMax

def pairLimit (z r b n x y : ℝ) : ℝ :=
  ∫ h, phiInf b n (circle h x n) * phiInf b n (circle h y n) ∂S01.diskLaw z r

def separationTime (x y : ℝ) : ℝ := Real.log (1 / ‖x - y‖) + 1
/-- Dimension d appears only in the leading exponent d*u (here d=1). -/
def nearEnvelope (C c : ℝ) (p : ℕ) (x y : ℝ) : ℝ :=
  if x = y then 0 else C * (1 + max 0 (separationTime x y)) ^ p *
    Real.exp (separationTime x y - c * barrier (separationTime x y))

/-- The genuine library edge length, with alpha the exponent of the disk field.
Its boundary parameter is gamma=√2*alpha. -/
def rawChaos (α z r : ℝ) (h : Fld (S01.diskWindow z r)) : Measure ℝ :=
  edgeLen (criticalExponent * α) (edgeInterval z r) (S03F1.evenFld (halfBallW z r) h)

/-- The unscaled line derivative limit D'. The frozen boundary limit is √2 D'. -/
def DiskCandidate (z r : ℝ)
    (M : Fld (S01.diskWindow z r) → Measure ℝ) : Prop :=
  Measurable M ∧ (∀ᵐ h ∂S01.diskLaw z r, S04.LocalFiniteOn (edgeInterval z r) (M h)) ∧
  ∀ K : Set ℝ, IsCompact K → K ⊆ edgeInterval z r →
  ∀ f : C(ℝ, ℝ), NonnegTest K f →
    AEMeasurable (fun h => ∫ x, f x ∂M h) (S01.diskLaw z r) ∧
    TendstoInMeasure (S01.diskLaw z r) (fun T h => derivMass T f h) atTop
      (fun h => ∫ x, f x ∂M h) ∧
    TendstoInMeasure (S01.diskLaw z r)
      (fun T h => Real.sqrt T * addMass 0 T f h) atTop
      (fun h => Real.sqrt (2 / Real.pi) * ∫ x, f x ∂M h) ∧
    TendstoInMeasure (S01.diskLaw z r)
      (fun α h => (∫ x, f x ∂rawChaos α z r h) / (2 * (criticalExponent - α)))
      (𝓝[<] criticalExponent) (fun h => ∫ x, f x ∂M h)

/-- Total choice, without embedding existence or support into an object. -/
def diskChaos (z r : ℝ) : Fld (S01.diskWindow z r) → Measure ℝ :=
  if h : ∃ M, DiskCandidate z r M then h.choose else fun _ => 0

/-- S04 units, as a positive measure on the reference sample space. -/
def boundaryReference (z r : ℝ) (h : Fld (S01.diskWindow z r)) : Measure ℝ :=
  ENNReal.ofReal criticalExponent • diskChaos z r h

end CriticalFK.S32
