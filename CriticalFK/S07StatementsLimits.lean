import CriticalFK.S07DefsLimitLaws

/-! A geometric limit is a coupling `Q` on the samples (`LimitSample`); the limiting
branch is `limitBranch w`, and "almost surely" always refers to `Q`. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.S07

/-- L5.4a, pp.53–55: raw stable pairs, localized weighted measures and finite
past marked laws converge. Tiny-perimeter selected jumps exhaust the corner;
all selection cutoffs may depend on the requested error and terminal size.
from: P4.6, L4.7, L5_1, X-Levy, X-Kammerer. -/
def L5_4a : Prop :=
  (∀ γ : ℕ → ℝ, (∀ n, S05.Subcritical (γ n)) → Tendsto γ atTop (𝓝 2) →
    PathWeakLimit (fun n => S05.stableLaw (γ n)) rawCauchyLaw) ∧
  (∀ γ starts z, GoodSequence γ starts z → WeightedRawConvergence γ starts z) ∧
  (∀ γ starts z, GoodSequence γ starts z → SelectedFiniteConvergence γ starts z) ∧
  (∀ z ∈ F04.positiveQuadrant, ∀ δ η : ℝ, 0 < δ → 0 < η →
    ∃ q, AdmissibleTest q ∧ cornerLaw z {v | selectedStop q v < v.1 ∧
      perimeter v (selectedStop q v).toNNReal < δ} > 1 - ENNReal.ofReal η) ∧
  ∀ z Q, IsGeometricLimit z Q → MarkedPastLaw Q limitBranch

/-- L5.4b, pp.55–56: actual closure maps are jointly tight and noncollapsed;
small offspring and the selected terminal post disk shrink in the parent.
from: L4.4, L4.5, L4.7, L4.9, P4.10, E4.1, L5_4a, X-Devlin. -/
def L5_4b : Prop :=
  (∀ γ starts z, GoodSequence γ starts z →
    ClosureTightness γ starts ∧ SmallChildren γ starts ∧ TerminalShrink γ starts z) ∧
  ∀ z Q, IsGeometricLimit z Q → NoncollapseLaw Q

/-- L5.4c, pp.55–56: protected collar accesses control trunk oscillations and
complete loop tours. The extraction retains their common length time changes.
The planar no-finger step must be proved, not inferred from hull capacity.
from: L4.8, L4.9, P4.10, L5_4a, L5_4b, X-Levy. -/
def L5_4c : Prop :=
  (∀ γ starts z, GoodSequence γ starts z →
    TrunkOscillation γ starts ∧ FullExtraction γ starts z) ∧
  ∀ z Q, IsGeometricLimit z Q → ∀ᵐ w ∂Q,
    let b := limitBranch w
    ContinuousOn (completedTrunk b) (Icc 0 b.exploration.lifetime.toNNReal)

/-- L5.4d, p.56: positive jump domains are distinct ordinary CLE4 interiors,
and their dense attachments exclude every nonempty constant trunk interval.
from: L5_1, L5_4a, L5_4b, L5_4c, X-SW-Soup, X-SSW-Radii. -/
def L5_4d : Prop := ∀ z Q, IsGeometricLimit z Q →
  PositiveCLE Q ∧ ∀ᵐ w ∂Q, NoPlateau (limitBranch w)

/-- L5.4, pp.53–57: every good subcritical sequence admits the joint
compact-survival limit, retaining closure maps, full tours and finite marked
laws. No terminal-duration convergence or critical-driver identification.
from: P4.6, L4.7, L5_4a, L5_4b, L5_4c, L5_4d. -/
def L5_4 : Prop := ∀ γ starts z, GoodSequence γ starts z → LimitConclusion γ starts z

end CriticalFK.S07
