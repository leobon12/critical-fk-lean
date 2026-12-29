import CriticalFK.S44StatementsTexts
import CriticalFK.S44StatementsNest
import CriticalFK.S44StatementsField
import CriticalFK.S07StatementsPolarity
import CriticalFK.S09StatementsLabels

/-! S44, statements 6: packets Q16 (contacts), Q17 (every split), Q18 (labels of the remaining front) of H05.
Order of the proof: Q16_contact for almost every split; Q17 carries it, with the laws, to every split and to random splits; Q16_curve and
Q16_exact are then said for random splits at once. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S44
open S07 hiding Side

/-! ## Q17: every split -/

/-- A law of a length `s`, a label `u` and labels `u n → u`, `u n ≠ u`. -/
def LabelSequence (μ : Measure (ℝ × ℝ × (ℕ → ℝ))) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ᵐ q ∂μ, 0 < q.1 ∧ 0 < q.2.1 ∧ q.2.1 < 1 ∧ (∀ n, 0 < q.2.2 n ∧ q.2.2 n < 1 ∧ q.2.2 n ≠ q.2.1) ∧
    Tendsto q.2.2 atTop (𝓝 q.2.1)

/-- Lengths and labels, a disk of this length with a root, a field with constant `c`. -/
def sequenceLaw (μ : Measure (ℝ × ℝ × (ℕ → ℝ))) (c : ℝ) : Measure ((ℝ × ℝ × (ℕ → ℝ)) × (S05.D × Fld dWin)) :=
  μ.bind fun q => ((S05.K 2 q.1).prod (levelLaw c)).map (Prod.mk q)

/-- **Q17, step 7 of H05** (pp. 64, 65): the exploration towards the label `u` agrees, up to each time, with the ones towards `u n`, `n` large.
from: Q13_target, Q13_transport; the target is not touched before the end (Q13_trunk), so a neighbourhood of it on the circle stays on the
boundary of the remaining domain; the points with the labels `u n` tend to it (`P101`: boundary labels are continuous). -/
def Q17_approach : Prop := ∀ (μ : Measure (ℝ × ℝ × (ℕ → ℝ))) (c : ℝ), LabelSequence μ → ∀ᵐ w ∂sequenceLaw μ c,
  let d := freshMarked w.2.1 w.1.2.1; let e := fun n => freshMarked w.2.1 (w.1.2.2 n)
  ∀ t, ∀ᶠ n in atTop, ∃ t', SameUntil d.1.2 d.2 (e n).2 (geo c d.1.2 d.2 w.2.2) (geo c d.1.2 (e n).2 w.2.2) t t'

/-- **Q17, lengths and clock for random splits.**
from: Q15_path (almost every split), Q17_approach with labels `u n` of a diffuse law near `u`, F04 (`cornerLaw` is continuous in the start,
no loss of mass: `F04.corner_lifetime`); increments of the lengths up to `t` are those of the branch towards `u n`; at the end the
total length tends to 0. -/
def Q17_clock : Prop := ∀ ρ : Measure (ℝ × ℝ), SplitLaw ρ → ∀ᵐ p ∂cutMix ρ, let b := cutReadout 2 p
  CornerRegular (branchPath b) ∧ Polarity (branchPath b) ∧ MatchedJumps b ∧ IntrinsicClock (branchPath b)

/-- **Q17, the return of the clock**: the quantum time of the end of a loop belongs to this raw time. Without it
`S07.inheritedConstant` would read the layer at a junk time. from: Q17_clock, Q13_dense. -/
def Q17_return : Prop := ∀ ρ : Measure (ℝ × ℝ), SplitLaw ρ → ∀ᵐ p ∂cutMix ρ,
  ∀ j ch, S05.rawCut 2 p.1 p.2 j = some ch → ch.positive = true →
    S05.completeAt 2 p.1 p.2 (S05.quantumClock 2 p.1 p.2 ch.time).toNNReal = ch.time

/-- **Q17, the laws for every split.**
from: Q15_path, Q15_marked, Q14_times, Q17_approach, Q17_clock; continuity in the split of `cornerLaw` and of the kernels `S05.J 2`, `S05.K 2`
(S04.L4_4_joint, S04.L4_4_labels); finitely many tests see the branch up to a time before the end. -/
def Q17_law : Prop := ∀ z ∈ F04.positiveQuadrant, CriticalMarkedCuttingLaw (cutLaw z) (cutReadout 2) z

/-! ## Q16: contacts -/

/-- **Q16, prescribed contacts have equal images**, almost every split: on ONE event for all pairs of occurrences.
Proof: `P149.contact_images_of_generators` leaves three cases. Tip copies and target copies: definition of `occurrenceImage`. A direct link: the
interval between the two occurrences lies above their common height; at a pinch point of a chain of beads (both ends of a bead are the
same point of the surface) and for matched points of a line (S41.GoodCut, equal lengths) the images agree; the general case by the beads
which contain the two occurrences, level after level, since they shrink (Q15_lengths) and their images shrink (Q13_loops, Q13_slow).
from: Q15_children, Q15_lengths, Q14_beads (first clause), S42.Q12_pair (`Shrinks`), `S06.E4_1`/`L4_9` only if the labels on the disks are compared
by boundary measures (`S41.GoodCut` has this). -/
def Q16_contact : Prop := ForSplits fun z => ∀ᵐ p ∂cutLaw z, let b := cutReadout 2 p
  ∀ u w : Occurrence (branchPath b), Contact (branchPath b) u w → occurrenceImage b u = occurrenceImage b w

/-- The same for random splits. from: Q16_contact, Q17_approach, Q17_clock (a link before the time `t` is a link of the branch towards `u n`;
heights on the initial front are shifted by the difference of the labels; the target copies by definition). -/
def Q16_contact_mixed : Prop := ∀ ρ : Measure (ℝ × ℝ), SplitLaw ρ → ∀ᵐ p ∂cutMix ρ, let b := cutReadout 2 p
  ∀ u w : Occurrence (branchPath b), Contact (branchPath b) u w → occurrenceImage b u = occurrenceImage b w

/-- **Q16, curves**: the trunk is simple up to the target, the disks are Jordan domains, positive ones miss the circle; the contour map is
continuous and begins at the source.
from: Q13_trunk, Q13_loops, Q13_meet and Q13_transport (level line and loops, for all marks independent of the field), Q17_clock (the quantum clock is
continuous and strictly increasing); components: S41.Q5_geometry (a line touches one side only, so a disk of level `n` is bounded by an
arc of the old side and the line); boundary labels: `P101`, `P112`. -/
def Q16_curve : Prop := ∀ ρ : Measure (ℝ × ℝ), SplitLaw ρ → ∀ᵐ p ∂cutMix ρ, let b := cutReadout 2 p
  CompletedSimpleTrunk b ∧ JumpGeometry b ∧
  (∀ a, b.exploration.geometry.trunk 0 = b.parent.point (toBool a) (sidePath (branchPath b) a 0)) ∧
  ∀ a, ContinuousOn (contourHeight (branchPath b) a) (Icc 0 (contourEnd (branchPath b) a)) ∧
    ContinuousOn (S09.branchPoint b a) (Icc 0 (contourEnd (branchPath b) a))

/-- **Q16, exact contacts** (L5.5, pp. 57-60): the quotient of the auxiliary sphere maps homeomorphically onto the sphere.
from: Q16_contact_mixed, Q16_curve, Q17_clock (`CornerRegular`, `Polarity`); `S07.L5_5b` (P144, proved), `S07.SphereMap_homeomorphism`,
`P149.exactContacts_of_homeomorphism`; regular set: the open disks and the outside, each with the map of its chart. -/
def Q16_exact : Prop := ∀ ρ : Measure (ℝ × ℝ), SplitLaw ρ → ∀ᵐ p ∂cutMix ρ, ExactContacts (cutReadout 2 p)

/-! ## Q18: labels -/

/-- **The input of S09 for the critical branch**.
from: Q17_clock, Q16_exact, Q16_curve (`labelInput_of` in `S44Glue.lean`). -/
abbrev LabelInput_critical := S09.LabelInput_critical

/-- At the time `t` the prefix map reads the boundary lengths of the remaining disk. -/
def FrontLabels (b : CriticalBranch) (t : ℝ≥0) : Prop :=
  ∀ c, b.exploration.remaining t = some c → ∀ a h, 0 ≤ h → h ≤ sidePath (branchPath b) a t →
    S09.Bstate b a t true h = c.point (toBool a) h

/-- **Q18, separation times**: the front of the remaining disk is the line which cuts it off, and lengths agree along the line.
from: Q14_pass (its proof), S41.C2 (`GoodCut`), S42.Q12_read, S09.U5_B_transmission (`P184.U5_B_transmission_of`, proved). -/
def Q18_pass : Prop := ForSplits fun z => ∀ a, ∀ᵐ u ∂volume.restrict (Ioo 0 (S05.sideValue z a)), ∀ᵐ p ∂cutLaw z,
  let b := cutReadout 2 p
  S09.LabelInput b → FrontLabels b (passTime a u b.exploration)

/-- **Q18, new `S09.U5_B_frontier_critical`**, without approximations by γ < 2, and for random splits: rational times and jump times.
Proof: repeated passages give a grid (as in Q14_times); `B` is continuous (S09.D5_B), the labels of the remaining disks are continuous from the
right (critical boundary measure of a decreasing sequence of domains, `S04.boundaryCritical`); then Q17_approach.
from: Q18_pass, Q14_times, Q13_restart, S09.D5_B, Q17_approach. -/
abbrev U5_B_frontier_critical := S09.U5_B_frontier_critical

/-- A fixed split as a random one. -/
theorem splitLaw_dirac {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) : SplitLaw (Measure.dirac z) :=
  ⟨inferInstance, (ae_dirac_iff (by
    exact (measurableSet_lt measurable_const measurable_fst).inter (measurableSet_lt measurable_const measurable_snd))).2 hz⟩

end CriticalFK.S44
