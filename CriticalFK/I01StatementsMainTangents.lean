import CriticalFK.I01DefsMainTangents
import CriticalFK.I01StatementsMainExperiment

/-! Closed main-tangent clauses of L10.12. They retain every labeled base
and every integer shift jointly, before any helper prescription. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.I01

/-- L10.12 joint-shift extraction, pp.182--183. from:
MainRawAdmissible,U10_3_scales,U10_3_liftEntropy,L10_12_extraction_actual,
countable J1 window tightness and compact extended offsets/oscillations. -/
def MainTangentExtractionExists : Prop :=
  ∀ (c : S20.ScaleParameters) (buffers : S19.Buffers)
    (s : ℕ → S20.LargeParameters) (interval : ℕ → ℕ),
    S20.AdmissibleSequence c s → PersistentFailure c buffers s interval →
    ∀ φ : ℕ → ℕ, StrictMono φ → ∃ (ψ : ℕ → ℕ)
      (μ : Measure (MainTangentArray c.moment)),
      StrictMono ψ ∧ IsMainTangentExtraction c buffers s interval (φ ∘ ψ) μ

/-- L10.12 absolute continuity, pp.182--183. from: MainRawDomination,
U10_3_liftEntropy,RawJointUpperMass. The smooth-position reference is the
owner's two-sided Cauchy law. No product law between bases is asserted. -/
def L10_12_absoluteContinuity_actual : Prop :=
  ∀ (c : S20.ScaleParameters) (buffers : S19.Buffers)
    (s : ℕ → S20.LargeParameters) (interval φ : ℕ → ℕ)
    (μ : Measure (MainTangentArray c.moment)),
    S20.AdmissibleSequence c s → PersistentFailure c buffers s interval →
    IsMainTangentExtraction c buffers s interval φ μ →
    ∀ h a j M, 0 < M → mainTangentWindowLaw μ h a j M ≪ S20.rawWindowReference j

/-- L10.12 stationarity, pp.182--183. from: U10_3_scales,
MainTangentExtractionExists, exchangeability of the actual bad-base tuple.
The shift identity is joint, while the marginal identity uses the actual
symmetry of the tuple lift, not an independence assertion. -/
def L10_12_stationarity_actual : Prop :=
  ∀ (c : S20.ScaleParameters) (buffers : S19.Buffers)
    (s : ℕ → S20.LargeParameters) (interval φ : ℕ → ℕ)
    (μ : Measure (MainTangentArray c.moment)),
    S20.AdmissibleSequence c s → PersistentFailure c buffers s interval →
    IsMainTangentExtraction c buffers s interval φ μ →
      μ.map (fun w h => w (h+1)) = μ ∧
      (∀ a a' : Fin c.moment, mainTangentLaw μ 0 a = mainTangentLaw μ 0 a') ∧
      ∀ᵐ w ∂μ, ∀ a, S20.DilationCoherent c.shellRatio (fun h => w h a)

/-- L10.12 core and halves, pp.182--183. from:
L10_12_absoluteContinuity_actual,L10_12_stationarity_actual,
raw Cauchy window dichotomy. Every shift/base is on the same event. -/
def L10_12_core_actual : Prop :=
  ∀ (c : S20.ScaleParameters) (buffers : S19.Buffers)
    (s : ℕ → S20.LargeParameters) (interval φ : ℕ → ℕ)
    (μ : Measure (MainTangentArray c.moment)),
    S20.AdmissibleSequence c s → PersistentFailure c buffers s interval →
    IsMainTangentExtraction c buffers s interval φ μ →
      ∀ᵐ w ∂μ, ∀ h a,
        (S20.SingularCore (w h a) ∨ S20.FiniteCore (w h a)) ∧
        (S20.FiniteCore (w h a) → (w h a).Coherent ∧
          (∀ j b k, (w h a).offsets j b k ≠ ⊤ ∧ (w h a).offsets j b k ≠ ⊥) ∧
          ∀ b, S20.TangentDip (w h a) b ∨ S20.TangentPositive (w h a) b)

/-- L10.12, pp.182--183, joint main component. from:
MainTangentExtractionExists,L10_12_absoluteContinuity_actual,
L10_12_stationarity_actual,L10_12_core_actual. -/
def L10_12_main : Prop :=
  MainTangentExtractionExists ∧ L10_12_absoluteContinuity_actual ∧
    L10_12_stationarity_actual ∧ L10_12_core_actual

theorem L10_12_main_of (he : MainTangentExtractionExists)
    (ha : L10_12_absoluteContinuity_actual) (hs : L10_12_stationarity_actual)
    (hc : L10_12_core_actual) : L10_12_main := ⟨he,ha,hs,hc⟩

end CriticalFK.I01
