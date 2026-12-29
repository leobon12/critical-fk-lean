import CriticalFK.I01DefsOrdinary
import CriticalFK.I01StatementsFinite
import CriticalFK.S18StatementsScale
import CriticalFK.S18StatementsRepairs

/-! Closed ordinary extraction obligations and Section 9 specializations. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.I01

/-- Simultaneous offset extraction, pp.124--128,156. from: P5_16,P5_17,
P5_18,D7_14,L7_21,L7_27,P8_5,OrdinaryProbability,DecoratedDiagonal.
Unlike S17.ScaleCompactness the probability space is selected AFTER j,T.
This is the ordinary component of the single common-existence package. -/
def OrdinaryExtractionExists : Prop :=
  ∀ (j : ℕ → ℕ) (T : ℕ → ℝ), StrictMono j → (∀ n, 0 < T n) →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (x : OrdinaryData Ω) (r : ℕ → ℕ),
      StrictMono r ∧ x.index = j ∘ r ∧ x.unit = T ∘ r ∧
      IsOrdinaryExtraction x ∧ HasOrdinaryUnitTransport x

/-- Structural reader/cover bridge, pp.156--160. from: D9_1_closed_records,
L7_21,P8_1,P8_5,L8_8,L9_4. ShellTransfer is a conclusion of the Section 8
cover theorem and is not buried in the definition of an ordinary extraction. -/
def OrdinaryExtractionInput : Prop :=
  ∀ (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
    ∃ α q a b : ℝ, 0 < α ∧ 0 < q ∧ q < 1 ∧ 0 < a ∧ 0 < b ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (x : OrdinaryExtractions Ω),
        S17.ExtractionInput x.val.law (x.val.passage ξ.val) (x.val.metric ξ D)
          shellGeometry prototypeShell ξ.val α q a b

/-- E9.1 prototype marginal identity, p.157. from: OrdinaryProbability,
finite primal-walk measurability and the finite marginal clause. -/
def OrdinaryCostMarginals : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : OrdinaryData Ω),
    IsOrdinaryExtraction x → ∀ (ξ : ℝ) (i : ℤ) (j : ℕ),
      x.law.map (fun ω =>
        (S17.windingCost (x.passage ξ i) ω j shellGeometry prototypeShell,
         S17.traversalCost (x.passage ξ i) ω j shellGeometry prototypeShell)) =
          jointPrototypeLaw (((x.index j : ℤ) - i).toNat)

/-- P9.7-no-gap, pp.167--170. from: L9_6,E9_9,U9_5a,E9_10,U9_5b,
U9_5c_joint,U9_5d,E9_11,U9_5e. -/
def P9_7_no_gap : Prop :=
  ∀ (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
    ∀ (Ω : Type) [MeasurableSpace Ω] (x : OrdinaryExtractions Ω),
      S18.P9_7_no_gap (x.val.comparison ξ D)

/-- P9.7-optima, pp.157,160. from: L7_21,L9_4,D9_1_closed_records. -/
def P9_7_optima : Prop :=
  ∀ (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
    ∀ (Ω : Type) [MeasurableSpace Ω] (x : OrdinaryExtractions Ω),
      S18.P9_7_optima (x.val.comparison ξ D)

/-- P9.7, pp.167--170. from: P9_7_no_gap,P9_7_optima. -/
def P9_7 : Prop :=
  ∀ (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
    ∀ (Ω : Type) [MeasurableSpace Ω] (x : OrdinaryExtractions Ω),
      S18.P9_7 (x.val.comparison ξ D)

/-- R9.10, p.172. from: P9_7,L9_4. -/
def R9_10 : Prop :=
  ∀ (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
    ∀ (Ω : Type) [MeasurableSpace Ω] (x : OrdinaryExtractions Ω),
      S18.R9_10 (x.val.comparison ξ D)

/-- E9.9-localization, p.167, for extractions with a finite upper optimum, as Proposition 9.7
asks. from: L9_4, L9_2, OrdinaryShortcutInput. -/
def E9_9_localization : Prop :=
  ∀ (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
    ∀ (Ω : Type) [MeasurableSpace Ω] (x : OrdinaryExtractions Ω),
      (x.val.comparison ξ D).C 0 < ∞ →
      ∀ᵐ ω ∂x.val.law, S18.E9_9_localization
        (x.val.passage ξ.val 0) ω (x.val.metric ξ D ω)

/-- A-winding-valid, pp.157,170. from: OrdinaryProbability,
OrdinaryExtractionInput,L9_3_repaired, finite topological circuit realization. -/
def A_winding_valid : Prop :=
  ∀ e : QuantileLevels, e.Positive → S18.A_winding_valid windingLaw e.upper

end CriticalFK.I01
