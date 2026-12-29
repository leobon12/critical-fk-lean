import CriticalFK.I01DefsAddressScales
import CriticalFK.I01StatementsMainExperiment
import CriticalFK.S21StatementsScales
import CriticalFK.S22StatementsAddress

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace CriticalFK.I01

/-- D10.2/E11.1 time normalization, pp.171,197. from: the explicit
F14.segmentBudget formula and its elementary logarithmic asymptotic. -/
def SegmentBudgetAsymptotic : Prop :=
  Tendsto (fun p : ℕ => (F14.segmentBudget p : ℝ) /
    ((p : ℝ) / Real.log p)) atTop (𝓝 (Real.pi ^ 2 / 2))

/-- E11.1 actual numerical input, p.197. from: SegmentBudgetAsymptotic.
No numerical regime beyond S20.AdmissibleSequence is introduced. -/
def AddressScaleAdmissible : Prop :=
  ∀ (c : S20.ScaleParameters) (s : ℕ → S20.LargeParameters),
    S20.AdmissibleSequence c s → (addressScales c s).Admissible

/-- E11.1 bounds, p.197. from: AddressScaleAdmissible, ScaleBounds.
The owner numerical lemma is general; this is its actual sequence. -/
def AddressScaleBounds : Prop :=
  ∀ (c : S20.ScaleParameters) (s : ℕ → S20.LargeParameters),
    S20.AdmissibleSequence c s → ∀ R : ℕ, 2 ≤ R →
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      (∀ H : ℕ, ∀ᶠ n in atTop, ∀ j ≤ ((addressScales c s).scale R n).J + H,
        (s n).pStar ^ a ≤ ((addressScales c s).scale R n).r j ∧
        a * Real.log (s n).pStar ≤ Real.log (((addressScales c s).scale R n).r j) ∧
        Real.log (((addressScales c s).scale R n).r j) ≤ b * Real.log (s n).pStar ∧
        0 < ((addressScales c s).scale R n).P j)

/-- E11.1 signed ratios, p.197. from: AddressScaleAdmissible,
SignedScaleRatios. R is fixed before the limit. -/
def AddressSignedRatios : Prop :=
  ∀ (c : S20.ScaleParameters) (s : ℕ → S20.LargeParameters),
    S20.AdmissibleSequence c s → ∀ R : ℕ, 2 ≤ R →
    ∀ (h : ℤ) (H : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ n in atTop,
      ∀ j ≤ ((addressScales c s).scale R n).J + H, 0 ≤ (j : ℤ) + h →
        |((addressScales c s).scale R n).P ((j : ℤ) + h).toNat /
          ((addressScales c s).scale R n).P j - (R : ℝ)^(-h)| < ε ∧
        1 / ((addressScales c s).scale R n).r j < ε ∧
        1 / ((addressScales c s).scale R n).P j < ε

/-- E11.1 general arithmetic source, p.197. from: SegmentBudgetAsymptotic,
the explicit numerical inequalities in ScaleSequence.Admissible. -/
def ScaleBounds : Prop := S21.ScaleBounds

/-- E11.1 general signed arithmetic source, p.197. from: ScaleBounds. -/
def SignedScaleRatios : Prop := S21.SignedScaleRatios

/-- E11.19, p.209. General change-of-density identity with its explicit
cardinality assumptions. from: E10_1. -/
def E11_19 : Prop := S22.E11_19

/-- U11.6a, p.210. General arithmetic and finite-graph statements.
from: L11_4,L11_5. No actual enumeration is assumed here. -/
def U11_6a : Prop := S22.U11_6a

/-- E11.19 actual index transport, p.209. from: mainBad_candidates,
E10_1_actual. Repeated labeled bases are preserved by the map. -/
def MainNaturalLiftIdentity : Prop :=
  ∀ (c : S20.ScaleParameters) (buffers : S19.Buffers)
    (s : ℕ → S20.LargeParameters) (interval : ℕ → ℕ) (n : ℕ),
    (S20.liftedLaw c (mainExperiment c buffers s interval) n).map
      (fun z => (z.1, fun a => (z.2 a).toNat)) =
        mainNaturalLift c buffers s interval n

/-- E11.19 actual mass lower bound, p.209. from: E11_19,
MainNaturalLiftIdentity,E10_1_actual. -/
def E11_19_actual : Prop :=
  ∀ (c : S20.ScaleParameters) (buffers : S19.Buffers)
    (s : ℕ → S20.LargeParameters) (interval : ℕ → ℕ),
    S20.AdmissibleSequence c s → PersistentFailure c buffers s interval →
    ∀ n, 0 < (s n).N → ∀ p : ℝ, 0 < p →
    ∀ A : Set (FiniteBalancedSample × (Fin c.moment → ℕ)), MeasurableSet A →
      ENNReal.ofReal p ≤ mainNaturalLift c buffers s interval n A →
      ENNReal.ofReal (p * Real.exp (((c.moment : ℝ) * c.exponents.tau *
        (c.exponents.b - 1) - c.failureExponent) * (s n).N)) ≤
        ((finiteBalancedLaw (s n).p).prod Measure.count) A

theorem AddressScaleAdmissible_of (h : SegmentBudgetAsymptotic) :
    AddressScaleAdmissible := by
  intro c s hs
  exact ⟨hs.1.1, hs.1.2.2.2.2.1, hs.2.1, hs.2.2.1, hs.2.2.2.1,
    hs.2.2.2.2, h.comp hs.2.2.1⟩

theorem AddressScaleBounds_of (ha : AddressScaleAdmissible) (hb : ScaleBounds) :
    AddressScaleBounds := by
  intro c s hs R hR
  obtain ⟨a,b,ha',hb',hbound,_⟩ := hb (addressScales c s) (ha c s hs) R hR
  exact ⟨a,b,ha',hb',hbound⟩

theorem AddressSignedRatios_of (ha : AddressScaleAdmissible)
    (hb : SignedScaleRatios) : AddressSignedRatios := by
  intro c s hs R hR
  exact hb (addressScales c s) (ha c s hs) R hR

end CriticalFK.I01
