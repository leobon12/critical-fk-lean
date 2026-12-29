import CriticalFK.S44DefsTree
import CriticalFK.S07DefsEndpoints

/-! S44, statements 3: the NEW TEXTS of the statements of S07 which the later sections use, over the exploration `crit`. After the switch
they stand in S07 under the same names. Order of the clauses as before, additions at the end. All six open corrections are inside:
(1) label rule: in `SignedExplorationSpec`; (2) `ForkContinuation`: last clause of `CountableContinuation`; (3), (4) `NoCommonChildAfter` and
random lists: `CompatibleLists`; mixtures of splits: `P5_3_mixed`; (5) trunk = level line: `S44StatementsLine`; (6) the clauses of P157 at the end
of `CountableConstruction` and `P5_7`. The clause of `P5_3` on limits from γ < 2 has disappeared. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S44
open S07

/-! ## The cut of one critical disk -/

/-- **New `S07.CriticalReadout_measurable`** (Q17). from: Q13_transport; `P101`, `P112` (charts, component charts, boundary labels are Borel);
continuity of the four paths of `crit` for every field. -/
def CriticalReadout_measurable : Prop := ∀ z ∈ F04.positiveQuadrant, CriticalReadoutMeasurable z

/-- What holds almost surely for the branch, on each sample. -/
def GoodCutBranch (b : CriticalBranch) : Prop :=
  ExactContacts b ∧ Polarity (branchPath b) ∧ CompletedSimpleTrunk b ∧ JumpGeometry b ∧ MatchedJumps b ∧ IntrinsicClock (branchPath b)

/-- **New `S07.P5_3`** (pp. 53, 63; text of H05, section 6): the prescribed critical branch has the two-sided Cauchy law, full-path pinch-marked jump
disks, past-only marked remaining disks, exact contacts, simple boundaries.
from: CriticalReadout_measurable, Q17_law, P5_3_mixed (`P5_3_of` in `S44Glue.lean`). -/
def P5_3 : Prop := ∀ s u : ℝ, 0 < s → 0 < u → u < 1 →
  let z := (s * u, s * (1 - u))
  CriticalReadoutMeasurable z ∧ CriticalMarkedCuttingLaw (cutLaw z) (cutReadout 2) z ∧
    ∀ᵐ p ∂cutLaw z, let b := cutReadout 2 p
      ExactContacts b ∧ Polarity (branchPath b) ∧ CompletedSimpleTrunk b ∧ JumpGeometry b ∧
      MatchedJumps b ∧ IntrinsicClock (branchPath b)

/-- **The almost sure clause for a random split**: the split of a caller has a diffuse law, and the null sets of all splits cannot be
put together afterwards. Fixed splits are the Dirac case. from: Q17_clock, Q16_curve, Q16_exact. -/
def P5_3_mixed : Prop := ∀ ρ : Measure (ℝ × ℝ), SplitLaw ρ → ∀ᵐ p ∂cutMix ρ, let b := cutReadout 2 p
  ExactContacts b ∧ Polarity (branchPath b) ∧ CompletedSimpleTrunk b ∧ JumpGeometry b ∧ MatchedJumps b ∧ IntrinsicClock (branchPath b)

/-! ## The exploration in the field -/

/-- **New `S07.P5_7a`** (pp. 63, 64). First clause as before; `S10.SignedDiskLaw` (loop soup) is replaced by the two facts of S43:
fair signs, and the cells are disjoint simple loops.
from: CritMap_exists, Q13_transport, Q13_layer, Q13_stop, Q13_signs, S43.U6_1a (`P5_7a_of` in `S44Glue.lean`). -/
def P5_7a : Prop := Measurable signedExplorationFamily ∧ ∀ c : ℝ,
  (S43.FairLabels dWin c ∧ S43.LayerIsLoops dWin c) ∧ ∀ x y : ℂ,
    x ∈ S04.boundaryCircle → y ∈ S04.boundaryCircle → x ≠ y →
    SignedExplorationSpec c x y (signedExploration c x y)

def NodeClauses (s c : ℝ) : Prop :=
  NodeGeometry (recursiveCoupling s c) c ∧ NodeField (recursiveCoupling s c) c ∧ LoopsSurvive (recursiveCoupling s c) c

/-- **New `S07.CountableConstruction`** (pp. 63-65).
from: R_launch, R_lists, R_fork, R_coupling, R_marked, R_nodes (`countable_of` in `S44Glue.lean`). -/
def CountableConstruction : Prop :=
  (∀ z ∈ F04.positiveQuadrant, ∀ c, CountableContinuation z c) ∧
  (∀ s c : ℝ, 0 < s → IsRecursiveCoupling s c (recursiveCoupling s c) ∧ TreeMarkedLaw s (recursiveCoupling s c) c) ∧
  ∀ s c : ℝ, 0 < s → NodeClauses s c

/-- **New `S07.P5_7`** (pp. 63-65). The first two conjuncts keep their places; the old third one is now `h.2.2.1`; the last one is new.
from: CountableConstruction, P5_7a (`P5_7_of` in `S44Glue.lean`). -/
def P5_7 : Prop :=
  (∀ z ∈ F04.positiveQuadrant, ∀ c, CountableContinuation z c) ∧
  (∀ s c : ℝ, 0 < s → IsRecursiveCoupling s c (recursiveCoupling s c) ∧
    TreeMarkedLaw s (recursiveCoupling s c) c) ∧
  (∀ c x y, x ∈ S04.boundaryCircle → y ∈ S04.boundaryCircle → x ≠ y →
    SignedExplorationSpec c x y (signedExploration c x y)) ∧
  ∀ s c : ℝ, 0 < s → NodeClauses s c

/-- **New `S07.P5_7b`** (p. 65), only the laws are changed.
from: L4.5, L4.9, P4.10, E4.1, P5_3, P5_7a, P5_7, X-Devlin (as before). -/
def P5_7b : Prop :=
  (∀ z ∈ F04.positiveQuadrant,
    (∀ᵐ p ∂cutLaw z, BranchProxy (cutReadout 2 p)) ∧
    ∀ t : ℝ≥0, ∀ᵐ p ∂cutLaw z, PostProxy (cutReadout 2 p) t) ∧
  (∀ s c : ℝ, 0 < s → ∀ᵐ w ∂recursiveCoupling s c, RecursiveProxy c w) ∧
  ∀ (F G : ℂ → ℂ), DifferentiableOn ℂ F IGBlueprint.D →
    DifferentiableOn ℂ G IGBlueprint.D → G '' IGBlueprint.D ⊆ IGBlueprint.D →
    ∀ z ∈ IGBlueprint.D,
      Real.rpow ‖deriv (F ∘ G) z‖ (S06.xi0 * (S06.Q0 - 2)) =
        Real.rpow ‖deriv F (G z)‖ (S06.xi0 * (S06.Q0 - 2)) *
        Real.rpow ‖deriv G z‖ (S06.xi0 * (S06.Q0 - 2))

/-! ## The parts of the recursive construction -/

/-- The first clause of `CountableContinuation`. from: Q13_transport, CriticalReadout_measurable, P5_3 (a requested child or post state exists
when the history shows it), `inheritedConstant` is Borel; induction over the launches. -/
def R_launch : Prop := ∀ z ∈ F04.positiveQuadrant, ∀ c, ∀ R, AdmissibleProtocol R →
  AEMeasurable (fun w : (S05.MarkedD × Fld dWin) × (ℕ → ℝ) =>
    launchFamily w.1.1 c w.1.2 w.2 R) ((signedInputLaw z c).prod freshUniforms) ∧
  ∀ᵐ w ∂(signedInputLaw z c).prod freshUniforms,
    LaunchEquations w.1.1 c w.1.2 w.2 R (launchFamily w.1.1 c w.1.2 w.2 R)

/-- **Lists of targets**: branches to different targets agree until these are separated, and have no common child afterwards; for random lists.
from: Q13_target, Q13_fork, Q13_transport, P5_3_mixed (clock and lengths are read from the cut disks, which are the same up to the
separation). -/
def R_lists : Prop := ∀ z ∈ F04.positiveQuadrant, ∀ c, CompatibleLists z c

/-- **The law after the separation.** from: Q13_fork (second part), Q13_fresh, `FullMarkedLaw` of P5_3 (independent disks given the lengths, root
at the pinch), Q13_transport (a fresh pair of disk and field has the family law). -/
def R_fork : Prop := ∀ z ∈ F04.positiveQuadrant, ∀ c, ForkContinuation z c

/-- **The recursion with the nested loops.** from: Q13_chart (positive children are loops of the layer), S43.U6_1a, S43.NestedDisk (the nested
loops of one field), Q13_fresh, `SignedNesting`. -/
def R_coupling : Prop := ∀ s c : ℝ, 0 < s → IsRecursiveCoupling s c (recursiveCoupling s c)

/-- **Laws at the nodes.** from: P5_3 and P5_3_mixed (split by a uniform mark), Q13_fresh, R_launch; induction over the jump labels. -/
def R_marked : Prop := ∀ s c : ℝ, 0 < s → TreeMarkedLaw s (recursiveCoupling s c) c

/-- **Geometry, fields, loops at the nodes**. from: Q13_fresh, Q13_transport (law `critLaw` for every constant and all marks which are
independent of the field), Q13_meet and Q13_chart (loops which are not met lie in one remaining component), R_coupling. -/
def R_nodes : Prop := ∀ s c : ℝ, 0 < s → NodeClauses s c

end CriticalFK.S44
