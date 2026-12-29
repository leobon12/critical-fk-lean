import CriticalFK.P469PlanDefs
import CriticalFK.P469CellPresent
import CriticalFK.S44StatementsMap
import CriticalFK.S07StatementsPolarity

/-! Eight independent remaining obligations. The clock, boundary, law,
conditional marks, and contact geometry are separate tasks. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P469
open S44

/-- Match raw probe births to the independent nested path, before recovering
the clock. Use `cell_clock_ends` (P469CellEnds), `child_nested_perimeter`
(P469Perimeter), and `corner_jump_is_discovery` (P469Exhaust).
Use Q15_children for the domains/signs; the order bounds in RawClockCoupling
allow a loop to be unfinished at its discovery coordinate. Transfer with
P469InputScale and Q14_scale before applying any jump-count limit. -/
def Gap1 : Prop :=
  Q14_link → Q14_beads → Q14_family → Q14_scale → S42.Q12_pair →
  Q15_children → Q15_roots →
  ∀ c : ℝ, ForSplits fun z => ∀ᵐ w ∂S07.signedInputLaw z c,
    ∀ v : S07.CornerPath, FitsNests (duoNests (duoOf c w)) v →
      S07.CornerRegular v → BirthData c w v

/-- Pure counting lemma, independent of fields and all other gaps. Reindex
with `raw_count_eq`/`enum_window_bij` (P469Reindex) and use
`enum_recovered_scaled` (P469Clock), ultimately P229.corner_clock.
The count differs from the closed-window path count at at most two time/side
slots, so multiplying the error by the threshold makes it vanish.
Zero time and a zero clock value are included. -/
def Gap2 : Prop :=
  ∀ (D : Type) (raw : S05.Offspring D) (v : S07.CornerPath) (a : ℝ≥0 → ℝ≥0),
    RawClockCoupling raw v a →
    (∀ T : ℝ≥0, (T : ℝ≥0∞) < v.1 → ∀ s, P229.SideClock (S07.sidePath v s) T) →
    ∀ r, S05.recoveredClock 2 raw 0 r = a r

/-- Identify the remaining boundary at almost every positive quantum time,
using `bead_bank_reading` (P469BankRead), row limits (P469RowLimit), and
the clock equation supplied explicitly below. First prove the raw identity
for P475.pathReadout with `exploration_length_path` (P469Readout).
No uniform tip estimate.
This gap has substantial boundary work beyond that switch. -/
def Gap3 : Prop :=
  Q14_link → Q14_beads → Q14_family → Q14_scale → S42.Q12_pair → Q15_children →
  ∀ c : ℝ, ForSplits fun z => ∀ᵐ w ∂S07.signedInputLaw z c,
    ∀ v : S07.CornerPath, FitsNests (duoNests (duoOf c w)) v →
      S07.CornerRegular v →
      (∀ r, S05.quantumClock 2 w.1 (signedSample c w).2 r =
        bankParameter (duoOf c w) (signedSample c w).2 r) →
      S05.duration 2 w.1 (signedSample c w).2 = v.1 →
      S05.lengthReadout 2 w.1 (signedSample c w).2 = v.2

/-- Transfer only the law and measurability of the actual path. The sample transport follows from `chordField_law` (P469InputLine),
`ae_input_marks` (P469Input), and measurable_crit; no concurrent proof file.
Matching actual offspring is deliberately a different gap. -/
def Gap4 : Prop :=
  Q14_link → Q14_beads → Q14_family → Q14_scale → S42.Q12_pair → Q15_lengths →
  ForSplits fun z =>
    AEMeasurable (fun p => S07.branchPath (S07.cutReadout 2 p)) (cutLaw z) ∧
    (cutLaw z).map (fun p => S07.branchPath (S07.cutReadout 2 p)) = S07.cornerLaw z

/-- Exhaust actual offspring and length jumps, assuming just the marginal
path law at the split. Use `matchedJumps_of_nest` (P469Exhaust), replacing
its GoodNode argument by `CellsPresent`: only cell_some_of_goodNode uses it.
`cells_present_forSplits` (P469CellPresent) supplies that weaker condition.
Use P469InputLine to transfer the sample event; regularity comes from
P149.L5_1_of. No polarity or marked law is used. -/
def Gap5 : Prop :=
  Q14_link → Q14_beads → Q14_family → Q14_scale → S42.Q12_pair →
  Q15_children → Q15_lengths →
  ForSplits fun z =>
    AEMeasurable (fun p => S07.branchPath (S07.cutReadout 2 p)) (cutLaw z) →
    (cutLaw z).map (fun p => S07.branchPath (S07.cutReadout 2 p)) = S07.cornerLaw z →
    ∀ᵐ p ∂cutLaw z, S07.MatchedJumps (S07.cutReadout 2 p)

/-- Disintegrate Q14_cells at the starting split, simultaneously for all
fixed finite address lists and bounded root-invariant disk tests. Use
P469Disintegrate/P469LinkedLaw for the measure comparison, canonical Borel
charts for a countable determining class, and `rooted_cellKernel`
(P469Kernel). Q14_scale upgrades to every perimeter; do not scale a clock.
Empty selections and absent cells retain their option factors. -/
def Gap6 : Prop :=
  Q14_link → Q14_beads → Q14_family → Q14_scale → S42.Q12_pair →
  Q14_cells → Q15_roots →
  ∀ c : ℝ, ForSplits (RootedCellLaw c)

/-- Lift a fixed-address conditional law to measurable, distinct selected
jumps. Partition by the countable address tuples determined by the nests,
then sum the fixed-address identities; no null set is chosen for each test.
Use `rooted_payload_of` (P469Payload), `traces_jump` (P469Nest), and
`decodeNests_eq` (P469Decoder); use the standard Borel path factorization
in P469Decoder, `decoded_law_forSplits` (P469PerimeterLaw), and sample
transport from P469InputLine. -/
def Gap7 : Prop :=
  Q14_link → Q14_beads → Q14_family → Q14_scale → S42.Q12_pair →
  Q15_children → Q15_roots → Q15_lengths → Q15_path →
  ForSplits fun z => RootedCellLaw 0 z → S07.FullMarkedLaw (cutLaw z) (S07.cutReadout 2)

/-- Produce a nested witness for the geometric trunk, not a density claim.
Use `ae_initial_clocks` (P469RootClock), `cell_clock_ends` (P469CellEnds),
and `nest_pair_clock` (P469Pair). The remaining geometric point is that an
even cell's mark 0 is the first contact of its CLE loop (Q13_meet and the
two-valued-set monotonicity used by Q15_children). Project the product
sample event onto the GFF; dense_foundAt is used only in assembly below.
No uncountable property is pushed to a record law. -/
def Gap8 : Prop :=
  Q13_meet → Q14_beads → Q14_family → S42.Q12_pair →
  ∀ᵐ h ∂zeroLaw, ContactNest h

private theorem fits_life {x : Duo} {v : S07.CornerPath}
    (h : FitsNests (duoNests x) v) :
    v.1 = ENNReal.ofReal (2 / Real.pi * (trunkLen .left x).toReal) := by
  obtain ⟨a, T, h0, _, _, _, ht, _⟩ := h
  have he := congrArg (fun p : ℝ × (ℝ × ℝ) => p.2.2)
    (Option.some.inj ((show duoNests x S07.Side.right [] =
      some (0, ((S41.len 2 .left x.1).toReal, (trunkLen .left x).toReal)) from rfl).symm.trans
      (h0 S07.Side.right)))
  exact ht.trans (congrArg (fun t => ENNReal.ofReal (2 / Real.pi * t)) he.symm)

private theorem duration_of_clock {d : S05.MarkedD} {g : S05.Geometry}
    {a : ℝ≥0 → ℝ≥0} {v : S07.CornerPath}
    (h : ∀ r, S05.quantumClock 2 d g r = a r)
    (hs : (⨆ r, (a r : ℝ≥0∞)) = v.1) : S05.duration 2 d g = v.1 := by
  simp only [S05.duration, h, ENNReal.ofReal_coe_nnreal]
  exact hs

private theorem actual_child_time {c : ℝ} {w : DiskInput} {j : ℕ}
    {ch raw : S05.PinchDisk S05.D}
    (hj : (branchInField w.1 c w.2).exploration.offspring j = some ch)
    (hr : S05.rawCut 2 w.1 (signedSample c w).2 j = some raw) :
    ch.time = (S05.quantumClock 2 w.1 (signedSample c w).2 raw.time).toNNReal := by
  change (S05.rawCut 2 w.1 (signedSample c w).2 j).map _ = some ch at hj
  rw [hr, Option.map_some] at hj
  exact congrArg S05.PinchDisk.time (Option.some.inj hj).symm

theorem Q15_lengths_plan (h1 : Gap1) (h2 : Gap2) (h3 : Gap3)
    (hL : Q14_link) (hB : Q14_beads) (hF : Q14_family) (hScale : Q14_scale)
    (h12 : S42.Q12_pair) (hC : Q15_children) (hR : Q15_roots) : Q15_lengths := by
  intro c s hs
  filter_upwards [decoded_law_forSplits hL hB hF h12 hScale c s hs,
    h1 hL hB hF hScale h12 hC hR c s hs,
    h3 hL hB hF hScale h12 hC c s hs,
    ae_restrict_mem measurableSet_Ioo] with u hd hb hr hu
  have hz : (s * u, s * (1 - u)) ∈ F04.positiveQuadrant :=
    ⟨mul_pos hs hu.1, mul_pos hs (sub_pos.2 hu.2)⟩
  have hc := P229.corner_clock hz
  have hreg := (P149.L5_1_of.2 _ hz).2.1
  rw [← hd.2.1] at hc hreg
  filter_upwards [hd.2.2, hb, hr, ae_of_ae_map hd.1 hc, ae_of_ae_map hd.1 hreg]
    with w hf hb hr hc hreg
  let v := decodeNests (duoNests (duoOf c w))
  obtain ⟨hraw, hsup, hlabels⟩ := hb v hf hreg
  have hclock : ∀ r, S05.quantumClock 2 w.1 (signedSample c w).2 r =
      bankParameter (duoOf c w) (signedSample c w).2 r :=
    h2 _ _ v _ hraw hc
  have hlife := duration_of_clock hclock hsup
  have hpath := hr v hf hreg hclock hlife
  have he : S07.branchPath (branchInField w.1 c w.2) = v := Prod.ext hlife hpath
  refine ⟨he ▸ fits_life hf, ?_, ?_⟩
  · obtain ⟨_, _, _, hfill, hshrink, htrace, _, _⟩ := hf
    intro side
    rw [he]
    have hN := And.intro (hfill (side7 side))
      (And.intro (hshrink (side7 side)) (htrace (side7 side)))
    simpa only [duoNests, ofSide7_side7] using hN
  · intro side σ j ch hj hch
    obtain ⟨raw, hraw, ht, hp⟩ := hlabels side σ j ch hj hch
    refine ⟨?_, hp⟩
    rw [actual_child_time hch hraw, hclock, Real.toNNReal_coe]
    exact ht

theorem Q15_path_plan (h4 : Gap4) (h5 : Gap5)
    (hL : Q14_link) (hB : Q14_beads) (hF : Q14_family) (hScale : Q14_scale)
    (h12 : S42.Q12_pair) (hC : Q15_children) (hLen : Q15_lengths)
    (hPol : S07.L5_5a) : Q15_path := by
  intro s hs
  filter_upwards [h4 hL hB hF hScale h12 hLen s hs,
    h5 hL hB hF hScale h12 hC hLen s hs,
    ae_restrict_mem measurableSet_Ioo] with u hl hm hu
  have hz : (s * u, s * (1 - u)) ∈ F04.positiveQuadrant :=
    ⟨mul_pos hs hu.1, mul_pos hs (sub_pos.2 hu.2)⟩
  have hr := (P149.L5_1_of.2 _ hz).2.1
  have hp := (hPol _ hz).1
  have hc := P151.corner_readouts hz
  rw [← hl.2] at hr hp hc
  refine ⟨hl.2, ?_⟩
  filter_upwards [hm hl.1 hl.2, ae_of_ae_map hl.1 hr,
    ae_of_ae_map hl.1 hp, ae_of_ae_map hl.1 hc] with p hm hr hp hc
  exact ⟨hr, hp.1, hm, hc.1⟩

theorem Q15_marked_plan (h6 : Gap6) (h7 : Gap7)
    (hL : Q14_link) (hB : Q14_beads) (hF : Q14_family) (hScale : Q14_scale)
    (h12 : S42.Q12_pair) (hCells : Q14_cells) (hC : Q15_children)
    (hR : Q15_roots) (hLen : Q15_lengths) (hPath : Q15_path) : Q15_marked := by
  intro s hs
  filter_upwards [h6 hL hB hF hScale h12 hCells hR 0 s hs,
    h7 hL hB hF hScale h12 hC hR hLen hPath s hs] with u hc hselect
  exact hselect hc

theorem Q13_dense_plan (h8 : Gap8) (hM : Q13_meet) (hB : Q14_beads)
    (hF : Q14_family) (h12 : S42.Q12_pair) : Q13_dense := by
  filter_upwards [h8 hM hB hF h12] with h hh
  obtain ⟨N, l, T, a, h0, hf, hs, ha, ha0, haT, hcontact⟩ := hh
  intro u v huv
  obtain ⟨σ, p, hσ, hp, he, ht⟩ := dense_foundAt hf hs h0 true
    (ha0.trans (ha.monotone (show 0 ≤ u from bot_le))) (ha huv) (haT v)
  obtain ⟨n, hn, heq⟩ := hcontact σ p hσ hp (he.2 rfl)
  rw [← heq] at ht
  exact ⟨n, hn, ha.lt_iff_lt.1 ht.1, ha.lt_iff_lt.1 ht.2⟩

end CriticalFK.P469

#print axioms CriticalFK.P469.Q15_lengths_plan
#print axioms CriticalFK.P469.Q15_path_plan
#print axioms CriticalFK.P469.Q15_marked_plan
#print axioms CriticalFK.P469.Q13_dense_plan
