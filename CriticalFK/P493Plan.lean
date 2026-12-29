import CriticalFK.P493PlanDefs

/-! R0 is closed in P493NearOff. The eight remaining R1 obligations below
have explicit shared contracts in P493PlanDefs. The last theorem is the checked assembly, not a proof of the gaps. -/
noncomputable section
namespace CriticalFK.P493
open S48

/-- Retain FullNear when the open coupling is constructed from DiskTheorem.
This is an existence assertion, not a strengthening of every Valid witness.
The repair must be retained at construction time; do not infer it from Valid. -/
def Gap1 : Prop :=
  StepOpen → DiskTheorem → PlanOpenConstruction

/-- Choose child frames simultaneously, keeping area tests on unpicked pieces.
Use diagonal_choice and spatial_frame_sequence (P493Diagonal.lean),
level_step_distinct (P493MatchedIndices.lean), and
unpinched_spatial_eventually (P493HoleFrame.lean). FullNear supplies the
unpicked frames and mass convergence; zero-perimeter pieces need no frame. -/
def Gap2 : Prop :=
  CapSphere → UnpinchedFrame → PlanChildSelection

/-- Count the full flags of each piece and bound the leftover half ring.
Use P84.area_apply / flag_card (P84Area.lean), P84.crossed_card
(P84Labels.lean), P191.flagArea_probability (P191AreaMarks.lean),
frame_side (P493FrameSide.lean), and induction on S48.Run.
The pieces have disjoint crossed-dart images, including the final survivor. -/
def Gap3 : Prop :=
  CapSphere → PlanCoreAccounting

/-- Transfer an unpicked child's area to its full parent flags.
Use the accounting contract, areaUnit_ratio (P493AreaScale.lean),
ChildAgree (S48DefsLevel.lean), and compact uniform continuity.
AreaNear plus total mass gives weak convergence on the child; small flags
make the non-area-preserving samePoint involution harmless in the limit. -/
def Gap4 : Prop :=
  CapSphere → PlanCoreAccounting → PlanChildTransport

/-- Subtract the selected core and transfer area outside its closed image.
Use the accounting and child-transport contracts, pieceDomain_disjoint /
area_split (P493AreaSplit.lean), and S09.WeakAreaTransfer
(S09StatementsMass.lean). Finite sums give lower bounds; exterior total
mass convergence bounds the remainder. ChildAgree puts the omitted core
in every eventual thickening of the hole. -/
def Gap5 : Prop :=
  CapSphere → S09.WeakAreaTransfer → PlanCoreAccounting →
    PlanChildTransport → PlanExteriorTransfer

/-- Assemble the deterministic geometry using the two separate contracts.
Use parent_spatial_frames and liftFamily_one (P493SpatialAssembly.lean);
CapSphere supplies exact parent caps and Level supplies positive size.
Apply the exterior-transfer contract to the very same parent frames, then
combine its two area inequalities with SpatialNear. This obligation has no probability or exceptional-event construction. -/
def Gap6 : Prop :=
  CapSphere → LevelMap → LevelLifts → NearHomeomorphism → LevelNear →
    PlanChildSelection → PlanExteriorTransfer → PlanDeterministicNear

/-- Bound bad nearness uniformly over all joint laws with the prescribed marginals.
Use eventually_all_couplings (P493UniformCouplings.lean),
stepConsistency_on / extend_fillings (P493OpenSubsequence.lean),
fresh_pinches_inMeasure (P493FreshPinches.lean), and the deterministic
contract. R0 and nullMeasurable_variable_nearOff (P493UniformEvent.lean)
supply measurable events. Tape is in the outside. -/
def Gap7 : Prop :=
  StepConsistency → S09.L5_12_fresh → PlanDeterministicNear → PlanUniformNear

/-- Finish the probabilistic and numerical assembly, with geometry supplied.
Use selection_bounds (P493SelectionBounds.lean), open_area_functions
(P493TreeArea.lean), open_perimeter_ae (P493OpenNumbers.lean),
open_outside_area_subseq (P493OpenAreaLimit.lean), number_bounds
(P493NumberBounds.lean), and filling_exceptional_cover (P493KernelCover.lean).
Use tapedOutside (P493Outside.lean); allow U to see its tape. -/
def Gap8 : Prop :=
  DiskTheorem → StepArea → S07.L5_1 → PlanOpenConstruction →
    PlanUniformNear → ReservoirTheorem

theorem ReservoirTheorem_plan
    (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) (h4 : Gap4)
    (h5 : Gap5) (h6 : Gap6) (h7 : Gap7) (h8 : Gap8)
    (hOpen : CriticalFK.S48.StepOpen)
    (hDisk : CriticalFK.S48.DiskTheorem)
    (hCap : CriticalFK.S48.CapSphere)
    (hUnpinched : CriticalFK.S48.UnpinchedFrame)
    (hMap : CriticalFK.S48.LevelMap)
    (hLifts : CriticalFK.S48.LevelLifts)
    (hHomeo : CriticalFK.S48.NearHomeomorphism)
    (hNear : CriticalFK.S48.LevelNear)
    (hCons : CriticalFK.S48.StepConsistency)
    (hPinch : CriticalFK.S09.L5_12_fresh)
    (hWeak : CriticalFK.S09.WeakAreaTransfer)
    (hArea : CriticalFK.S48.StepArea)
    (hJumps : CriticalFK.S07.L5_1) : CriticalFK.S48.ReservoirTheorem := by
  have hcore : PlanCoreAccounting := h3 hCap
  have htransport : PlanChildTransport := h4 hCap hcore
  have hexterior : PlanExteriorTransfer := h5 hCap hWeak hcore htransport
  have hdet : PlanDeterministicNear := h6 hCap hMap hLifts hHomeo hNear
    (h2 hCap hUnpinched) hexterior
  exact h8 hDisk hArea hJumps (h1 hOpen hDisk) (h7 hCons hPinch hdet)

#print axioms NearOffMeasurable_of
#print axioms ReservoirTheorem_plan
end CriticalFK.P493
