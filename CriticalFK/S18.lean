import CriticalFK.S18DefsChecks
import CriticalFK.S18StatementsUnits
import CriticalFK.S18StatementsModification
import CriticalFK.S18StatementsVisits
import CriticalFK.S18StatementsScale
import CriticalFK.S18StatementsInterfaces
import CriticalFK.S18StatementsRepairs
import CriticalFK.S18StatementsAccounting
import CriticalFK.S18StatementsCapsRepair
import CriticalFK.S18StatementsGeometryRepair

/-! Logical assemblies only. The named propositions are obligations, not
axioms or proved probabilistic/geometric assertions. Owner-supplied data
parameters remain explicit throughout these assemblies. -/
noncomputable section
open Set MeasureTheory IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.S18

/-- Assemble support/finite-list construction with the full recipe effect. -/
theorem L9_6_of {Ω I X : Type} [MeasurableSpace Ω] [MeasurableSpace I]
    [MeasurableSpace X] [StandardBorelSpace Ω] [StandardBorelSpace I]
    [StandardBorelSpace X] {O : Window} {W : ℕ → Type}
    (x : ModificationInput Ω I X O W) (m : ℕ) (K e a' : ℝ)
    (n : ℕ) (recipes : Fin n → Recipe) (δ : ℝ)
    (hn : 0 < n) (hδ : 0 < δ)
    (hU9_4c : ∀ a, (recipes a).Supported
      (Metric.closedBall 0 (x.geometry.inner - x.geometry.clearance)) (Metric.ball 0 2))
    (hEffect : L9_6_effect x m K e a' recipes δ) : L9_6 x m K e a' :=
  ⟨n, recipes, δ, hn, hδ, hU9_4c, hEffect⟩

/-- Gap elimination plus order, attainment and offset conversion is rigidity.
No field modification or counting theorem is assumed globally by this theorem. -/
theorem P9_7_of {Ω : Type} [MeasurableSpace Ω] {O : Window} {W : ℕ → Type}
    (x : ComparisonInput Ω O W) (hgap : P9_7_no_gap x) (hopt : P9_7_optima x) :
    P9_7 x := by
  intro hdiv hpos hfin
  have heq : x.c 0 = x.C 0 := le_antisymm hopt.1 (hgap hdiv hpos hfin)
  let a : ℝ≥0 := (x.C 0).toNNReal
  have ha : (a : ℝ≥0∞) = x.C 0 := ENNReal.coe_toNNReal (ne_of_lt hfin)
  have hapos : 0 < a := by
    have hh : (0 : ℝ≥0∞) < (a : ℝ≥0∞) := ha.symm ▸ hpos
    exact_mod_cast hh
  exact ⟨a, hapos, hopt.2 a ha.symm (heq.trans ha.symm)⟩

theorem L9_8_of {E Ω : Type} [MeasurableSpace Ω] {O : Window} {W : ℕ → Type}
    (q : QuantileInput E Ω O W) (hratio : E9_12 q) (hretest : U9_6a q) :
    L9_8 q := ⟨hratio, hretest⟩

theorem P9_9_of {E Ω : Type} [MeasurableSpace Ω] {O : Window} {W : ℕ → Type}
    (q : QuantileInput E Ω O W)
    (extractions : (ℕ → ℝ) → (ℕ → ℕ) →
      Set (ComparisonInput Ω O W × ComparisonInput Ω O W))
    (state : Ω → ST2.State) (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric)
    (hgrowth : E9_13_model q) (hlocal : U9_6e q extractions state ξ D) :
    P9_9 q extractions state ξ D := ⟨hgrowth, hlocal⟩

#print axioms L9_6_of
#print axioms P9_7_of
#print axioms L9_8_of
#print axioms P9_9_of
#print axioms A_pos
#print axioms upperOptimum_threshold
#print axioms zeroRecipe_supported

end CriticalFK.S18
