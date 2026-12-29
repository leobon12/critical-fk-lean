import CriticalFK.I01StatementsActual8
import CriticalFK.P703Tests
import CriticalFK.P571Modulus
import CriticalFK.P350Normal

/-! P541: the repaired array of germ readings. A chart which is no homeomorphism has an empty
family. That all profiles are then Borel is `P541.Gap5` (P541Plan.lean), not proved here. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P541
open CriticalFK.I01

/-- `I01.germArray`, repaired. -/
def germArray {M : Type} (unit : ℕ → ℝ) (s : GermSample M) :
    S12.VariationalArray (fun _ : ℕ => ST1.Sphere) where
  area j := ENNReal.ofReal (unit j) • S15.roundArea
  family j q k := {γ | ∃ h : ST1.Sphere ≃ₜ ST1.Sphere, (∀ p, s.2.1 j p = h p) ∧
    (tests q k).Accepts (S12.curveRead ((⟨h.symm, h.symm.continuous⟩ : C(ST1.Sphere,ST1.Sphere)).comp γ))}

/-- `I01.germDataOf` with the repaired array. -/
def germDataOf {M : Type} [MeasurableSpace M] (μ : Measure (GermSample M)) (unit : ℕ → ℝ) :
    S15.GermData (GermSample M) :=
  S15.variationalGermData (gaugedLaw μ) (fun s => s.1) (germArray unit) testSupport
    (fun x θ => regauge (rotationGauge x θ))

/-- The OLD text of `I01.L8_2_similarity_actual`, before ruling K37; it is not a step and nobody proves
it. It only stands in `P541.Gap6`, which is not used any more. -/
def L8_2_similarity_repaired : Prop :=
  ForActualGerms (fun M _ μ unit => ∀ Φ : GermSample M → ℝ, Measurable Φ → (∃ B : ℝ, ∀ s, |Φ s| ≤ B) →
    (∀ n, @Measurable (GermSample M) ℝ ((germDataOf μ unit).localProfileSigma 0 n) inferInstance Φ) →
    ∃ c : ℝ, ∀ a : ℂ, a ≠ 0 → ∀ᵐ x ∂(volume : Measure ℂ), ∀ᵐ s ∂μ, Φ (regauge (recentering a x) s) = c)

end CriticalFK.P541
