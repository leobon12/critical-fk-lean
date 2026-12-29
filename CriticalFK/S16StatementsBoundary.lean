import CriticalFK.S02DefsMetric
import CriticalFK.S15DefsShells
import CriticalFK.S18Defs
import CriticalFK.S17StatementsComparison

/-! Boundary coverage of Section 9. S17 owns every port, passage and comparison
object; these statements reuse those definitions rather than defining copies. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S16

/-- U9.units, pp.155–156. P_j=2^j and w_i=2^(−ξi); adding i log 2 multiplies
the REFERENCE metric by w_i⁻¹. A fixed finite edge-splitting error vanishes
only when the deterministic denominators diverge.
from: L2.10, P2.16, X-DG. No graph-cost Weyl law is asserted. -/
def U9_units : Prop :=
  (∀ j : ℕ, S15.perimeterUnit j = (2 : ℝ)^j) ∧
  (∀ (ξ : ℝ) (i : ℤ), 0 < ξ → 0 < S18.weight ξ i ∧
    Real.exp (ξ * ((i : ℝ) * Real.log 2)) = (S18.weight ξ i)⁻¹) ∧
  (∀ (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
    ∀ (U : Window) (h : Fld U) (b : ℝ) (x y : U),
      S02.localMetric ξ D U (shift h b) (x,y) =
        ENNReal.ofReal (Real.exp ((ξ : ℝ)*b)) * S02.localMetric ξ D U h (x,y)) ∧
  (∀ (T a b : ℕ → ℝ) (k : ℕ), (∀ n, 0 < T n) → Tendsto T atTop atTop →
    (∀ n, |a n - b n| ≤ k) →
      Tendsto (fun n => (a n-b n)/T n) atTop (𝓝 0))

/-- U9.mesh, p.156. Flag mesh gives face-star and primal-edge diameter at most
2δ, eventual primal witnesses for every finite strict tube/port instruction,
and primal-vertex intersection whenever two drawn walks intersect.
from: P8.5, U8.5e, X-Topology.
Exact owner contract, including loops, bridges and repeated occurrences. There
is no bound on tube-witness edge count or prescribed-endpoint attachment cost. -/
def U9_mesh : Prop := S17.U9_mesh

/-- Countable-test building block of D9.1: the infimum is taken in [0,∞],
with the empty path family equal to ∞. All strict spatial margins precede n→∞.
from: L7.20, P8.7, L8.8, L2.10, P2.16, X-DG. -/
def UpperInfimalEquivalence : Prop :=
  ∀ (Ω : Type) (O : Window) (W : ℕ → Type) (E : S17.PassageData Ω O W)
    (d : P02.Distance O) (C : ℝ≥0) (ω : Ω),
    S17.UpperAt E d C ω ↔
      ∀ p : S17.PortInstruction O, p.IsOpen →
        let L : ℝ≥0∞ := ⨅ (γ : C(unitInterval,O)) (_ : ∃ s t, γ s ≠ γ t)
          (_ : P02.curveLength d γ < ∞) (_ : S17.StrictlyFollows p γ), P02.curveLength d γ
        L < ∞ → ∀ ε : ℝ≥0, 0 < ε → ∀ᶠ n in atTop,
          ∃ w : W n, E.available ω n w ∧ S17.Follows p (E.draw ω n w) ∧
            E.cost ω n w ≤ (C : ℝ≥0∞)*L + ε

/-- D9.1, pp.156–157. The owner's open-port upper and compactly protected
subpath lower comparisons define completed measurable events and are invariant
under equivalent probability representatives. Upper comparisons equivalently
test infimal internal lengths of finite strict instructions.
from: L7.20, P8.7, L8.8, L2.10, P2.16, X-DG; S17.D9_1.
Repair: all marked subpaths belong to the retained array, empty infima are ∞,
and upper endpoints are chosen inside open ports. -/
def D9_1 : Prop := S17.D9_1 ∧ UpperInfimalEquivalence

end CriticalFK.S16
