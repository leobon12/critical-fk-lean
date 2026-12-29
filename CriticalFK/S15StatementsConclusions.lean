import CriticalFK.S15StatementsBudgets
import CriticalFK.S15StatementsGerms

noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.S15

/-- U8.5-tangent, p.147. On the actual positive-probability small-flow limsup
there are directional finite-normalized-EL germs on a positive-area set. A
countable axis net yields ONE deterministic axis with positive product measure.
Cost is the original countable buffered profile, never a selected random limit.
from: U8.5-occupation, U8.3-buffer, L7.4, U8.1-traffic; X-Rectifiable, X-Measure. -/
def U8_5_tangent {Ω : Type} [MeasurableSpace Ω]
    (p : Prototype Ω) (ε : ℝ) (K : Set ℂ) (Θ : ℕ → ℝ)
    (cost : Ω → ℂ → ℝ → ℕ → ℝ≥0∞) : Prop :=
  (∀ i, MeasurableSet {z : Ω × ℂ | DirectionalGerm (cost z.1) z.2 (Θ i)}) ∧
  (∀ᵐ ω ∂p.law.restrict (smallMeasurements p ε),
    0 < volume {x | x ∈ K ∧ ∃ i, DirectionalGerm (cost ω) x (Θ i)}) ∧
  ∃ i, 0 < (p.law.prod (volume.restrict K))
    {z | DirectionalGerm (cost z.1) z.2 (Θ i)}

/-- U8.5-transverse, p.147. The common-square argument rules out EVERY family
of arbitrarily small quantile counterexamples. This negative form is deliberately
used for the final logic-only assembly of P8.3. Its proof must use one common
radius and the full two crossing families, not reciprocity of chosen subfamilies.
from: U8.5-record, U8.5-tangent, L8.2, U8.4-rotation, U8.1-reciprocity. -/
def U8_5_transverse {Ω : Type} [MeasurableSpace Ω] (p : Prototype Ω) : Prop :=
  ¬ (∀ ε₀ : ℝ, 0 < ε₀ → ε₀ ≤ 1/4 →
    ∃ ε : ℝ, 0 < ε ∧ ε < ε₀ ∧ ¬ PositiveLowerScale (p.quantile ε))

/-- Scalar last line of U8.5-transverse. Constants may depend on the selected
outcome/radius, but they are finite and independent of the discrete index.
from: U8.1-reciprocity. -/
def U8_5_transverse_product : Prop :=
  ∀ (b : ℕ → ℝ) (u v : ℕ → ℝ≥0∞) (C₁ C₂ : ℝ),
    0 ≤ C₁ → 0 ≤ C₂ → Tendsto b atTop (𝓝 0) →
    (∀ᶠ j in atTop, u j * v j = 1) →
    ¬ (∀ᶠ j in atTop, u j ≤ ENNReal.ofReal (C₁ * b j) ∧
      v j ≤ ENNReal.ofReal (C₂ * b j))

variable {Ω X : Type} [MeasurableSpace Ω] [MetricSpace X]
  [MeasurableSpace X] [BorelSpace X]

/-- U8.5-raw, pp.147–148. The actual common diverging extraction has density
and advance budgets in RAW units 1. Constants are fixed across all ordinary
comparable tests; each test and finite N retains its own eventual discrete index.
from: E8.1, P8.1, L7.21, L7.26, U8.5-charge, U8.5-advance. -/
def U8_5_raw (d : RawReadouts Ω X) : Prop :=
  Tendsto d.perimeter atTop atTop →
    ∃ c C a : ℝ, 0 < c ∧ 0 < C ∧ 0 < a ∧
      ∀ᵐ ω ∂d.law, ∀ U : Set ℂ, d.ordinaryTest U →
        DensityBudget (fun j => d.area j ω) (fun j => d.project j ω)
          (fun _ => 1) U c C a

/-- C8.4a, pp.147–148. ALL curves with a fixed spherical advance have one
common eventual positive EL lower bound. The localized bound and cutoff may
depend on the realized cover/end positions; never on the particular path.
from: U8.5-raw, U8.5-charge, U8.5-advance, D8.1-EL. -/
def C8_4a (d : RawReadouts Ω X) : Prop :=
  ∀ᵐ ω ∂d.law, ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧
    ∀ᶠ j in atTop, ENNReal.ofReal c ≤ extremalLength (d.area j ω) (d.sphericalAdvance j ω δ)

/-- C8.4b, pp.147–148. Uniform c for comparable-radius/buffer ring geometry;
EVERY FIXED ring has its OWN cutoff. This is ∃c ∀R ∃j₀(R), not ∃j₀ ∀R.
Strict countable sandwiches include arbitrary centers and radii and bands around
an omitted end if their traversed subbands avoid it (repair G7).
from: U8.5-raw, U8.2-conversion, U8.5-charge, U8.5-advance, D8.1-EL. -/
def C8_4b (d : RawReadouts Ω X) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᵐ ω ∂d.law, ∀ R : RoundRing,
    d.allowedRing R → R.Valid →
      ∀ᶠ j in atTop, ENNReal.ofReal c ≤ extremalLength (d.area j ω) (d.ringFamily j ω R)

/-- U8.5-volume, p.148. Actual exact-area-one readouts satisfy both raw bounds.
The proof transports each supported local budget by L7.27's retained OLD
normalization constant and P7.19's unseen reservoir, then exhausts countable tests.
This is a conclusion on the fixed exact-area data, not conditioning on {area=1}.
from: L7.26, L7.27, P7.19, T1.1, U8.1-conformal. -/
def U8_5_volume (exact : RawReadouts Ω X) : Prop := C8_4a exact ∧ C8_4b exact

/-- C8.4, pp.147–148. Both bounds in every good diverging extraction and in
its exact-area-one local transfer. Geometric data and extraction are parameters;
no EL or density budget is assumed in the raw data structure.
from: C8.4a, C8.4b, U8.5-volume. -/
def C8_4 (raw exact : RawReadouts Ω X) : Prop :=
  C8_4a raw ∧ C8_4b raw ∧ C8_4a exact ∧ C8_4b exact

/-- General supported local transfer used in U8.5-volume. Domination of the
LOCAL field/profile joint law suffices for every Borel budget event; no arbitrary
full-input event is conditioned on a null area event.
from: L7.26, L7.27, P7.19. -/
def U8_5_volume_local : Prop :=
  ∀ (A B L V : Type) [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace L] [MeasurableSpace V]
    (P : Measure A) (Q : Measure B) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (field : A → L) (exactField : B → L) (read : A → V) (exactRead : B → V),
    Measurable field → Measurable exactField → Measurable read → Measurable exactRead →
    Q.map (fun b => (exactField b, exactRead b)) ≪ P.map (fun a => (field a, read a)) →
    ∀ E : Set (L × V), MeasurableSet E →
      P {a | (field a, read a) ∈ E} = 1 → Q {b | (exactField b, exactRead b) ∈ E} = 1
end CriticalFK.S15
