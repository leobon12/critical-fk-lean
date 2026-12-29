import CriticalFK.I01StatementsActual11

/-! The three parts of L11.12 and (11.20) for the actual codes (task I03): the plans
are valid, the sum over exact choices is subexponential, and the deterministic gain.
Together with `JointLaminarBound_shifted` they give both statements (I01TopActual11Gain). -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.I01

/-- pp.200--202, 206--208. For large sizes every plan of a retained code satisfies the
geometric conditions, with a ratio `κ` of logarithms which depends on the exponents only;
there is at most one test for each occupied box, one charge for each test, and `o(N)`
labels. from: S21.EnumerationFacts, S21.D11_2_TimeNodes, AddressScaleBounds,
AddressScaleAdmissible, the definitions in I01DefsActual11Code. -/
def PlansValid_actual : Prop :=
  ∀ (ξ : ℝ) (e : S19.Exponents) (B Cb aPlus bMinus : ℝ), 0 < B →
  ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧ ∀ d R : ℕ, 64 ≤ R →
  ∀ tolerance base slope r₀ : ℝ, 0 < tolerance → ∀ h : ℕ,
    ForCodes (failureScales ξ e B Cb aPlus bMinus d R) h tolerance base slope
      fun err f F => ∀ c ∈ F.keep 0, ∀ i,
        (F.plan 0 c i).scales.R = R ∧ (F.plan 0 c i).Valid r₀ κ ∧
        F.windows 0 ≤ c.total (F.depth 0) ∧ (F.auxiliary 0 c i).K ≤ F.windows 0 ∧
        ((F.auxiliary 0 c i).entries : ℝ) ≤ err * f.scales.N ∧
        ((F.chunks 0 : ℝ) + F.forced 0) ≤ err * f.scales.N

/-- (11.18) and pp.200, 209. The sum over representatives, bins and shared moves of the
forced payments has only the cost `o(N+V)`: positions are averaged in their finest boxes,
the span payment pays the sharing partitions (the stride tends to infinity).
from: S22.E11_18, S22.U11_5e, S21.L11_3, S21.EnumerationFacts, S22.LaminarUniformError,
PlansValid_actual. -/
def PaymentSum_actual : Prop :=
  ∀ (ξ : ℝ) (e : S19.Exponents) (B Cb aPlus bMinus θ c₂ C₀ : ℝ), 0 < B →
    0 < θ → θ < 1 → 0 < c₂ → 0 < C₀ → ∀ d R : ℕ, 64 ≤ R →
  ∀ tolerance base slope : ℝ, 0 < tolerance → ∀ h : ℕ,
    ForCodes (failureScales ξ e B Cb aPlus bMinus d R) h tolerance base slope
      fun err f F => ∀ c ∈ F.keep 0,
        ∑ i, ENNReal.ofReal (Real.exp (C₀ * ((F.chunks 0 : ℝ) + F.forced 0))) *
          (F.plan 0 c i).forcedPayment θ c₂ ≤
        ENNReal.ofReal (Real.exp (err * (f.scales.N + F.V 0 c)))

/-- p.210, the deterministic part of (11.20): for every exact choice the rank gain, the main
tests and the auxiliary tests pay the cost, up to the losses of irregular nodes `o(N)`,
imprecise rows `C ε(N+V)`, bounded factors `Cs V/log R` and the ends of the timeline `2N`.
from: S21.L11_4, S21.L11_5, S21.D11_2_Graph, S21.E11_8, S22.P11_10, AddressScaleBounds,
AddressSignedRatios, PlansValid_actual. -/
def CodeGain_actual : Prop :=
  ∀ (ξ : ℝ) (e : S19.Exponents) (B Cb aPlus bMinus lambda θ β : ℝ),
    0 < B → ShellExponents lambda θ β →
  ∃ Cs : ℝ, 0 < Cs ∧ ∀ d : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ R₀ : ℕ, 64 ≤ R₀ ∧ ∀ R : ℕ, R₀ ≤ R →
  ∀ tolerance base slope : ℝ, 0 < tolerance → ∀ h : ℕ,
    ForCodes (failureScales ξ e B Cb aPlus bMinus d R) h tolerance base slope
      fun err f F => ∀ c ∈ F.keep 0, ∀ i,
        F.cost lambda 0 c ≤ (F.plan 0 c i).profit + (F.plan 0 c i).shellProfit lambda θ +
          lambda * Real.log R / 2 * (F.auxiliary 0 c i).K + 2 * f.scales.N +
          C * (tolerance + (R:ℝ)⁻¹) * (f.scales.N + F.V 0 c) +
          Cs * F.V 0 c / Real.log R + err * (f.scales.N + F.V 0 c)

end CriticalFK.I01
