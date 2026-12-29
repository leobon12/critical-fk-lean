import CriticalFK.P468PlanCore

/-! Seven independent pieces remaining in P468. The deterministic domain bijection,
sign parity, positive side, positive root, and the marginal root law are already proved. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped Classical ENNReal NNReal
namespace CriticalFK.P468
open S44 P25

/-- Transfer the geometric regularity to the actual signed-input sample space.
Use CritMap_exists and Q13_loops, S44Bridge.lean (critLaw_gen), and
P468LoopGeometry.lean (loop_domains, loop_closures_disjoint, rings_disjoint).
Use the explicit chordField law and P281.presc_marks; keep all uncountable
path assertions on samples, not on the pushforward geometry law. -/
def Gap1 : Prop := ∀ c : ℝ, ForSplits fun z => ∀ᵐ w ∂S07.signedInputLaw z c,
  GeometryData w.1 (duoOf c w) (sampleGeometry c w)

/-- Transport the first clause of Q14_beads to signed disk samples, at every length.
Use Q14_link, Q14_beads, Q14_scale; S44Splits.lean (forSplits_of_scale, ae_scale),
P468ChartScale.lean and P468NodeScale.lean for the normalized piece charts.
Construct measurable versions on fields before transporting the good-node event;
do not infer a non-invariant event directly from invariant test integrals. -/
def Gap2 : Prop := ∀ c : ℝ, ForSplits fun z => ∀ᵐ w ∂S07.signedInputLaw z c,
  NodesGood (duoOf c w)

/-- Realize the auxiliary field by one infinite alternating cutting tree.
P468LoopCells.lean: loop_coupling; P468TreeLists.lean: ae_treeLines, ae_treePockets;
P468TreeBanks.lean: ae_treeGeometry; P468Subtree.lean: ae_standard_subtree_no_touch;
P468OldPartition.lean: ae_old_regions_full. Add the independent quantum field,
then use measurable full-measure subsets/disintegration to project the witness.
The existential is on signed samples, not an AE assertion on map readouts. -/
def Gap3 : Prop := ∀ c : ℝ, ForSplits fun z => ∀ᵐ w ∂S07.signedInputLaw z c,
  ∃ ω : Om, TreeData (duoOf c w) ω

/-- Determine the free (negative) birth side from the side of the old pocket.
Use P468TreeClock.lean (old_marks_ordered), P468TreeBoundary.lean (odd_disk_rim_cover),
P468TreeBirth.lean and P468TourRange.lean to remove completed loop detours.
Then read the sign of the centered Loewner map in S05.birthSide, using
IGBlueprint/Lib/N7_2LoewnerLim.lean (tendsto_side_loewner); use raw_side from
P468PositiveSide.lean. Only odd levels remain. -/
def Gap4 : Prop := ∀ (d : S05.MarkedD) (x : Duo) (g : S05.Geometry) (ω : Om),
  GeometryData d x g → TreeData x ω → NodesGood x →
  ∀ s σ v, cell s x σ = some v → ¬ Even σ.length →
  ∀ j ch, S05.rawCut 2 d g j = some ch →
    ch.chart '' IGBlueprint.D = P114.Ma d '' v.region → ch.side = sideNo s

/-- Identify the physical closing point of an odd-level disk with its infinity mark.
Use P468TreeClock.lean (old_marks_ordered), P468TreeBirth.lean (old_parent_born),
P468TourOrder.lean (tour_no_earlier_ring) and P468TourRange.lean (tour_range_closed).
Compare the last trunk-bank time with the birth time, including earlier loop detours;
transfer through cell_match_forward in P468CellMatch.lean. No side calculation
or quantum measure assertion is needed. -/
def Gap5 : Prop := ∀ (d : S05.MarkedD) (x : Duo) (g : S05.Geometry) (ω : Om),
  GeometryData d x g → TreeData x ω → NodesGood x →
  ∀ s σ v, cell s x σ = some v → ¬ Even σ.length →
  ∀ j ch, S05.rawCut 2 d g j = some ch →
    ch.chart '' IGBlueprint.D = P114.Ma d '' v.region → RootAt d v false ch

/-- Obtain simultaneous critical chaos regularity for all occupied cell fields.
Use Q14_beads/Q14_cells and Q14_link, with Q14_scale for every length.
P468Recenter.lean: critical_disk_good_area; P468BoundaryLaw.lean:
critical_disk_full_boundary, critical_boundary_full_moved; P468Area.lean:
critical_good_chg. Countably intersect the cell events and transport measurable
full-measure versions, retaining both boundary charts at 0 and infinity. -/
def Gap6 : Prop := ∀ c : ℝ, ForSplits fun z => ∀ᵐ w ∂S07.signedInputLaw z c,
  CellRegular (duoOf c w)

/-- Compare two charts of the same rooted quantum disk, assuming its physical root.
Use P468Nodes.lean (cell_charted), P468CellMatch.lean (cell_match_forward) and
P112Parent.lean (pinch_run) to identify the incoming prime via the Jordan boundary.
The chart transition is a disk automorphism: P104Rep.lean and P468State.lean
(critical_root_moved) supply field, area and boundary covariance. No birth-time,
side or sample-law argument remains here. -/
def Gap7 : Prop := ∀ (c : ℝ) (w : S05.MarkedD × Fld dWin) (ω : Om),
  GeometryData w.1 (duoOf c w) (sampleGeometry c w) →
  TreeData (duoOf c w) ω → NodesGood (duoOf c w) →
  ∀ s σ v, cell s (duoOf c w) σ = some v →
  P47.CriticalGood v.duo.1 → CriticalBoundaryFull2 v.duo.1 →
  ∀ j ch, S05.rawCut 2 w.1 (sampleGeometry c w) j = some ch →
  ch.chart '' IGBlueprint.D = P114.Ma w.1 '' v.region →
  RootAt w.1 v (decide (Even σ.length)) ch →
  ∀ f : S05.D → ℝ≥0∞, S05.RootInvariant 2 f →
    f (S05.pinchChild 2 w.1 (sampleGeometry c w) ch).disk =
      f (rootedDisk v.duo.1 (decide (Even σ.length)))

theorem Q15_children_plan (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) (h4 : Gap4) :
    CriticalFK.S44.Q15_children := by
  intro c l hl
  filter_upwards [h1 c l hl, h2 c l hl, h3 c l hl] with u hu hn ht
  filter_upwards [hu, hn, ht] with w hw hN hT
  obtain ⟨ω, T⟩ := hT
  apply children_from_sides hw T hN
  intro s σ v hv j ch hj he
  by_cases hp : Even σ.length
  · exact raw_positive_side hw.marks T.loops T.geometry T.pockets hw.tour
      hw.domains hw.disjoint hN T.lines hv hp hj he
  · exact h4 w.1 (duoOf c w) (sampleGeometry c w) ω hw T hN s σ v hv hp j ch hj he

theorem Q15_roots_plan (h1 : Gap1) (h2 : Gap2) (h3 : Gap3)
    (h5 : Gap5) (h6 : Gap6) (h7 : Gap7) : CriticalFK.S44.Q15_roots := by
  constructor
  · intro c l hl
    filter_upwards [h1 c l hl, h2 c l hl, h3 c l hl, h6 c l hl] with u hu hn ht hr
    filter_upwards [hu, hn, ht, hr] with w hw hN hT hR
    obtain ⟨ω, T⟩ := hT
    intro s σ j v ch
    dsimp only
    intro H hv hc f hf
    obtain ⟨v', ch', hv', hc', he, -, -⟩ := H
    have ev : v' = v := Option.some.inj (hv'.symm.trans hv)
    have ec : ch' = ch := Option.some.inj (hc'.symm.trans hc)
    subst v'; subst ch'
    obtain ⟨raw, hj, eraw⟩ := Option.map_eq_some_iff.1 hc
    subst ch
    change raw.chart '' IGBlueprint.D = _ at he
    rw [cell_parent_image hw.marks hv] at he
    have hroot : RootAt w.1 v (decide (Even σ.length)) raw := by
      by_cases hp : Even σ.length
      · simpa only [hp, decide_true] using raw_positive_root hw T hN hv hp hj he
      · simpa only [hp, decide_false] using
          h5 w.1 (duoOf c w) (sampleGeometry c w) ω hw T hN s σ v hv hp j raw hj he
    exact h7 c w ω hw T hN s σ v hv (hR s σ v hv).1 (hR s σ v hv).2 j raw hj he hroot f hf
  · intro p hp e f mf hf
    exact critical_rooted_integral p hp e mf hf

end CriticalFK.P468
#print axioms CriticalFK.P468.Q15_children_plan
#print axioms CriticalFK.P468.Q15_roots_plan
