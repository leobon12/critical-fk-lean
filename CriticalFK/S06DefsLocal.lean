import CriticalFK.S06DefsGeometry

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LQGMetric IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.S06

/-- A simultaneous fixed-domain family. This specification is NOT an assumed
structure on the input: `localProxy` is total, and D4.6 separately asserts that
the good branch exists. Normalization is tied to the actual library metric.
LocGFF, including random correlated continuous additions, is the stated law class. -/
def LocalVersion (F : ∀ U : Window, Fld U → ℂ → ℂ → ℝ≥0∞) : Prop :=
  (∀ U, LocalProxyRule U (F U)) ∧
  (∀ U (μ : Measure (Fld U)), MoT.Anc.LocGFF U μ → IsConnected (points U) →
    ∀ᵐ h ∂μ, InteriorMetric (points U) (F U h)) ∧
  (∀ (U V : Window), V ≤ U → ∀ μ : Measure (Fld U), MoT.Anc.LocGFF U μ →
    ∀ᵐ h ∂μ, ∀ p : InteriorPath (points V),
      length (F U h) p.1 0 1 = length (F V (restrictField V h)) p.1 0 1)

/-- One total choice of the family, not separate uncoordinated domain choices. -/
def localProxy : ∀ U : Window, Fld U → ℂ → ℂ → ℝ≥0∞ :=
  if h : ∃ F, LocalVersion F then h.choose else fun _ _ x y => edist x y

/-- Each finite list on either side has a common approach point to the chosen strip end.
The cost of each branch is its OWN tail bound, not a sum over the number of labels. -/
def AccessBoundLocal (γ θ s : ℝ) (h : CriticalFK.S04.StripField) (m : Measure ℂ)
    (K : ℝ≥0∞) : Prop :=
  ∀ right : Bool, ∀ n : ℕ, ∀ z : Fin n → ℂ,
    (∀ i, (z i).im = 0 ∨ (z i).im = Real.pi) → ∀ ε > 0,
    ∃ v : ℂ, v ∈ points quantumStrip ∧
      dist (CriticalFK.S04.compactify v) (if right then 1 else -1) < ε ∧
      ∃ p : Fin n → InteriorPath (points quantumStrip), ∀ i,
        (p i).1 0 = v ∧ dist (CriticalFK.S04.compactify ((p i).1 1))
          (CriticalFK.S04.compactify (z i)) < ε ∧
        weightedLength (localProxy quantumStrip h) (upperWeight γ) (p i).1 ≤
          K * ENNReal.ofReal (s ^ beta γ) *
            (m {w | w.im = (z i).im ∧
              (if right then (z i).re ≤ w.re else w.re ≤ (z i).re)} /
                ENNReal.ofReal s) ^ alpha γ θ + ENNReal.ofReal ε

lemma localProxy_spec (h : ∃ F, LocalVersion F) : LocalVersion localProxy := by
  simp only [localProxy, dite_eq_left h]
  exact h.choose_spec
example (h : ¬∃ F, LocalVersion F) (U : Window) (g : Fld U) (z : ℂ) :
    localProxy U g z z = 0 := by simp [localProxy, h]
end CriticalFK.S06
