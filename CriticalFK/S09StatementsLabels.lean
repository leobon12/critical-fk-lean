import CriticalFK.S09DefsBranchLabels
import CriticalFK.S07DefsSigned

noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical ENNReal NNReal
namespace CriticalFK.S09

/-- Deterministic input supplied by D5.2/P5.3, not a new definition of a
critical law. The full exact contact relation remains S07.Contact. -/
def LabelInput {D : Type} (b : S07.Branch D) : Prop :=
  S07.CornerRegular (S07.branchPath b) ∧ S07.ExactContacts b ∧
  (∀ a, b.exploration.geometry.trunk 0 =
    b.parent.point (S07.toBool a) (S07.sidePath (S07.branchPath b) a 0)) ∧
  ∀ a, ContinuousOn (S07.contourHeight (S07.branchPath b) a)
      (Icc 0 (S07.contourEnd (S07.branchPath b) a)) ∧
    ContinuousOn (branchPoint b a) (Icc 0 (S07.contourEnd (S07.branchPath b) a))

/-- D5.B, pp.75–76: last-hit prefix choices exist, all linked choices give
the same image, and the label map is continuous on the completed state-height
domain. This makes the topology in the printed definition explicit (repair R2).
from: D5_2, P5_3, L5_5. -/
def D5_B : Prop :=
  ∀ (D : Type) (b : S07.Branch D), LabelInput b →
    (∀ a (p : BranchPrefixDomain b a),
      (branchPrefixChoices b a p.val.1 p.val.2).Nonempty ∧
      sSup (branchPrefixChoices b a p.val.1 p.val.2) ∈
        branchPrefixChoices b a p.val.1 p.val.2 ∧
      ∀ r ∈ branchPrefixChoices b a p.val.1 p.val.2,
        branchPoint b a r = B b a p.val.1 p.val.2) ∧
    (∀ a, Continuous (branchPrefixMap b a)) ∧
    (∀ a u, 0 ≤ u → u ≤ S07.contourEnd (S07.branchPath b) a →
      0 ≤ S07.contourHeight (S07.branchPath b) a u →
      B b a u 0 = b.parent.chart b.parent.target) ∧
    (∀ a (t : ℝ≥0) post, (t : ℝ≥0∞) < (S07.branchPath b).1 →
      (post = false → 0 < t) →
      Bstate b a t post (stateHeight (S07.branchPath b) a t post) =
        b.exploration.geometry.trunk t) ∧
    ∀ a h, 0 ≤ h → h ≤ S07.sidePath (S07.branchPath b) a 0 →
      Bstate b a 0 true h = b.parent.point (S07.toBool a) h

/-- Measurability of the total prefix selector on measurable continuous
contour families; existence is a hypothesis only on the queried domains.
from: D5_B, compact closed last-hit selection. -/
def PrefixMeasurability : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω]
    (height physical : Ω → C(ContourTime, ℝ)),
    Measurable height → Measurable physical →
    ∀ (v : Ω → ContourTime) (h : Ω → ℝ), Measurable v → Measurable h →
      Measurable (fun ω => boundaryLabel ⟨height ω, physical ω⟩ (v ω) (h ω))

/-- U5.B transmission, pp.75–76: a sustained height keeps its physical
label, including non-strict ties and both aperture endpoints.
from: D5_B, D5_2, P5_3. -/
def U5_B_transmission : Prop :=
  ∀ (D : Type) (b : S07.Branch D), LabelInput b →
    ∀ a u v h, 0 ≤ u → u ≤ v → v ≤ S07.contourEnd (S07.branchPath b) a →
      0 ≤ h → (∀ r ∈ Icc u v, h ≤ S07.contourHeight (S07.branchPath b) a r) →
      B b a u h = B b a v h

/-- The subcritical compact-contour and same-field boundary convergence used
in U5.B, at ONE time and one label. No assertion about B at the limiting frontier occurs here. -/
def FrontierApproximationAt {D : Type} (b : S07.Branch D) (t : ℝ≥0)
    (c : S05.Component D) (a : S07.Side) (h : ℝ) : Prop :=
    ∃ (e : ℕ → C(ContourTime, ℝ)) (q : ℕ → C(ContourTime, ℂ))
      (u r : ℕ → ContourTime) (h' : ℕ → ℝ),
      Tendsto (fun n => (u n : ℝ)) atTop
        (𝓝 (S07.contourAfter (S07.branchPath b) a t /
          S07.contourEnd (S07.branchPath b) a)) ∧
      Tendsto h' atTop (𝓝 h) ∧
      (∀ ε > 0, ∀ᶠ n in atTop, ∀ s : ContourTime,
        |e n s - S07.contourHeight (S07.branchPath b) a
          (s * S07.contourEnd (S07.branchPath b) a)| < ε ∧
        dist (q n s) (branchPoint b a
          (s * S07.contourEnd (S07.branchPath b) a)) < ε) ∧
      (∀ n, r n ≤ u n ∧ e n (r n) = h' n ∧
        ∀ s, r n ≤ s → s ≤ u n → h' n ≤ e n s) ∧
      Tendsto (fun n => q n (r n)) atTop (𝓝 (c.point (S07.toBool a) h))

/-- U5.B, the deterministic half of the identification: where the subcritical marked
branches approximate the label `h` of the frontier at `t`, the prefix is the actual
frontier length label in the same chart. from: D5_B, L4_8, L5_4, L5_6, P4_10. -/
def U5_B_frontier : Prop :=
  ∀ (D : Type) (b : S07.Branch D), LabelInput b →
    ∀ (t : ℝ≥0) c, (t : ℝ≥0∞) < (S07.branchPath b).1 →
      b.exploration.remaining t = some c →
      ∀ a h, 0 ≤ h → h ≤ S07.sidePath (S07.branchPath b) a t →
      FrontierApproximationAt b t c a h →
      Bstate b a t true h = c.point (S07.toBool a) h

/-- U5.B identification, p.75, for the ACTUAL critical branch: at matched jump post
fronts and at deterministic times the prefixes are the perimeter labels of the
continuing disk. The deterministic times are the rational ones, all on one event; at
all times at once the boundary measure of the varying chart is not controlled.
from: U5_B_frontier, D5_B, L4_8, L5_4, L5_6, P4_10, S07.P5_3. -/
def U5_B_frontier_critical : Prop := ∀ ρ : Measure (ℝ × ℝ), S07.SplitLaw ρ → ∀ᵐ p ∂S07.cutMix ρ,
  let b := S07.cutReadout 2 p
  S09.LabelInput b → ∀ t : ℝ≥0, (t : ℝ≥0∞) < (S07.branchPath b).1 →
    ((∃ q : ℚ, Real.toNNReal q = t) ∨ S05.SelectedJump b.exploration t) →
    ∀ c, b.exploration.remaining t = some c →
    ∀ a h, 0 ≤ h → h ≤ S07.sidePath (S07.branchPath b) a t →
      S09.Bstate b a t true h = c.point (S07.toBool a) h

/-- U5.B, pp.75–76. from: U5_B_frontier, U5_B_frontier_critical, U5_B_transmission. -/
def U5_B : Prop := U5_B_frontier ∧ U5_B_frontier_critical ∧ U5_B_transmission

/-- C5.13, p.76: EVERY physical point has finitely many labels on EACH
fixed frontier; no finiteness of the historical contact class is asserted.
from: D5_B, D5_2, L5_5 (S07.Polarity). -/
def C5_13 : Prop :=
  ∀ (D : Type) (b : S07.Branch D), LabelInput b →
    S07.Polarity (S07.branchPath b) →
    ∀ (t : ℝ≥0) post z, (t : ℝ≥0∞) < (S07.branchPath b).1 →
      (post = false → 0 < t) → (branchFrontierFiber b t post z).Finite

def LabelInput_critical : Prop := ∀ ρ : Measure (ℝ × ℝ), S07.SplitLaw ρ → ∀ᵐ p ∂S07.cutMix ρ, S09.LabelInput (S07.cutReadout 2 p)

end CriticalFK.S09
