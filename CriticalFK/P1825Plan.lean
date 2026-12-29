import CriticalFK.P1825Match
import CriticalFK.P1825Convert
import CriticalFK.P1785
import CriticalFK.P1562
import CriticalFK.P887Plan
import CriticalFK.P1295Plan

/-! P1825: PLAN of `P559.Gap5`, `Gap6`, `Gap7`, `P887.Gap9`, `Gap10` (questions with finitely many windows).

Idea. T = tree of an entry which is not fresh, Q = tree of a question to the SAME disk with K tiny windows, window number j around
the j-th label of the entry on the disk and around the first label of the pool of the disk in this window (`Fit`). The node a of T
has the same disk as SOME node a' of Q with the same length (`Matched`). The ranks a and a' can differ, because nothing is claimed
about the end of the route of Q. Two entries with one payload and one mode use one question; a' is the same for both, because the
perimeters agree and one question has no ties between siblings; so the two trees are equal (`below_unique`, proved).

Proved: the matching in a finite map (`Matching_of`), the choice of the question (`fit_exact`), the comparison (`compare`,
`below_unique`), units and renumbering (`Facts.moved`), payload question = question in the original map with all coordinates
(`entry_question`), few addresses a' (`deep_tight`), passage to the limit (`pass`, `link_ae`), and everything in this file. `P559.Gap5` needs no open piece. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1825
open I01 P559 P887

/-- For almost every sample, no probability estimate: use `P1785.fine_ae`. By
`P1665.block_reach` the callers below the entry are primary callers at finitely many addresses; there the paths, labels, sources
converge (`P1697.Typ`: `conv.node`; `P1697.label_lim'`, `source_lim'`, `left_lim'`). Size: `P1291Entries.rank_big`, `P1562`. Both sides long until
θ before the end: `P1785.Falling` and `Held` (`P1291Paths`). The child of rank i is a jump of fixed size: `P1311.jump_limit`,
`P1665Kids`; so it is cut off before the end, and θ is chosen after the finitely many jumps on the way. First label on the rim:
an inherited child keeps a part of the rim of positive length (`P1697Cases`, `P1311Strand`), labels are dense, `P1697.absent_ev`: labels
which are absent in the limit are absent for large sizes. Source of a fresh child: its limit is not 0.
A stopped terminal is strictly before the end of its route, so its target is still on its rim (`P1665.terminal_reach`).
Doubtful: the root of a stopped terminal is not a primary node; use `P1785Old` (`term`) for a = [] and primary nodes below. -/
def Gap1 : Prop := Firmly

/-- For almost every sample. K, N are fixed before ε, so only finitely many labels and finitely
many callers (prefixes of a) matter: it is enough that, in the limit, no label of the list lies at an end of the arc which a caller below
the entry shares with the rim of the entry, at the slot 0 of the entry, or at the active slot of such a caller. The arc is read from
the path of the parent (running minimum at the jump, `P1311Strand`, `P1697Route`, `P1697Spot`), which depends on the targets of the way only;
another label is independent of it and uniform; a target itself keeps distance κ, since both sides are long when the child is cut off.
Tools: `P964.keyed_ae` (labels are independent of the keys below), `P1697Route` (`kid_label`, `child_spot`), `P1697.outside_of`, `P1665.block_reach`.
The bound ε·|D| ≤ ρP: |D|/P converges. Doubtful: whether `P1697` states distance from the ENDS of the arc or only presence. -/
def Gap2 : Prop := Clearly

/-- One surface, nodes which continue the list of the entry. Finite relations which pass to the limit with
`P1785.closed_limit`, as `P1785.old_ae` does for the root: `out` (label not on the rim of the entry, so not on a smaller rim: closed);
`order` (closed at pairs of different labels; two labels which are both outside have order 0 at finite size); `run.start`
(first eligible label, `FanCaller.target`, `P1785Closed`); `run.up`, `run.low` (`P1785Low.node_low`, `P1785.falling_ae`, `positivity_of`);
`kids` (`P1665Kids`, `P1311.jump_limit`, distinct jumps `P1159.Nice.ties`; at the root too, also for terminals). Work at the primary
nodes given by `P1665.block_reach`. Doubtful: nothing in the statement. -/
def Gap3 : Prop := S48.TreeExists → S48.FanTheorem → OnOld fun _ _ e T => Reg e T

/-- Payload only. For fixed w, b, k ≠ k' and κ, η: the probability that both children have perimeter
at least κP and differ by less than δP is at most η for δ small, uniformly for large sizes; then `P1295.joint_open_le`. As in
`P1825.tight_at` (copy it): `P1664.Gap4_of` (payload disks against the fan law), `P1662.Gap2_of` (the word of the node b is a peeling word),
`P1663.Gap3_of` (split not pinched, survivor small), `P1825.place_at`. What remains is a fact on ONE peeling word, uniformly over splits
in a compact set: two large steps do not have almost the same size (`S08.L5_10b` coupling and distinct jumps of the corner path,
`P1159.Nice.ties`, `P662` `JumpDistinct`; argue by contradiction along a sequence of splits). Doubtful: nothing in the statement. -/
def Gap4 : Prop := S48.TreeExists → S48.FanTheorem → OnOld fun i u _ _ => NoTies i u

/-- Labels of the entry: in (0,1], infinitely many inside (the common part of the rims has positive length). Labels of
the pool of the disk itself (`own`, seen at the root of every question): independent, uniform on the slots, and independent of the mode,
because an entry which is not fresh never reads this pool: `P1664.SpotBlind` and `P1664.Gap4_of` give it at finite size. In the limit: law of
(mode, labels j ≤ J) = law of the mode times uniform variables on [0,1]; irrational, dense, no label of the entry. Doubtful: whether
`SpotBlind` covers the mode of a stopped terminal (its pool belongs to a larger disk, so the statement is true). -/
def Gap5 : Prop := S48.TreeExists → S48.FanTheorem → OnOld fun i u e _ => Spread e.2.2.1 (own u i)

section Assembly
variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {F : LocalReaders} {L : BlockLimits Ω}

/-- All facts on one entry, for almost every joint record. -/
theorem facts_ae (g1 : Gap1) (g2 : Gap2) (g3 : Gap3) (g4 : Gap4) (g5 : Gap5) (h1 : S48.TreeExists)
    (h3 : S48.FanTheorem) (hd : L7_15_dense_actual) (hp : IsBlockExtraction p F L) {c : FiniteChartCode} (hc : c.Separable)
    (b : Fin c.blocks) : ∀ᵐ x ∂jointEnvelope p L c, ∀ i,
      Facts i (localInput c b x).1 ((localInput c b x).2 i) (continuation c b i x) := by
  have hf := P505.FiniteFanRealization_of
  have hread := P967.readout_borel
  have hcut := P967.cut_borel
  refine ae_all_iff.2 fun i => ?_
  filter_upwards [P1294.fresh_joint hd hp c hc b i, P1294.numbered_joint hread hcut hf hp c hc b i,
    P1786.root_marks hread hcut hf hp c hc b i, P1786.root_zero hread hcut hf hp c hc b i, P1562.absent_or_pos h1 h3 hp c hc b,
    link_ae Matching_of g1 g2 h1 h3 Ω p F L hp c hc b i, g3 h1 h3 Ω p F L hp c hc b i, g4 h1 h3 Ω p F L hp c hc b i,
    g5 h1 h3 Ω p F L hp c hc b i] with x a1 a2 a3 a4 a5 a6 a7 a8 a9
  refine ⟨a1, fun he => ⟨a2, ?_, fun a ha => a5 i a ha⟩, a7, a6, a8, a9⟩
  obtain ⟨v, hv, -⟩ := a3 he
  refine ⟨v, hv, ?_⟩
  have := a4 he
  rw [hv] at this
  exact this

/-- The description of the root, for almost every joint record. -/
theorem root_ae (h1 : S48.TreeExists) (h3 : S48.FanTheorem) (hp : IsBlockExtraction p F L) {c : FiniteChartCode}
    (hc : c.Separable) (b : Fin c.blocks) (i : ℕ) : ∀ᵐ x ∂jointEnvelope p L c,
      P1785.Rec (P1785.term c b i) i (localInput c b x).1 ((localInput c b x).2 i) (continuation c b i x) := by
  have hm := P1289.FiniteReaders_of P967.readout_borel P967.cut_borel P505.FiniteFanRealization_of Ω p F L hp c hc
  let g : BlockJoint c → BlockRecord := fun x => (localInput c b x, fun i => continuation c b i x)
  have hg : Measurable g := (measurable_localInput c b).prodMk (measurable_pi_iff.2 fun i => measurable_continuation c b i)
  refine Measure.ae_sum_iff.2 fun bound => ?_
  have hz := (ae_allCharts p c _).1 (P1785.raw_ae (b := b) h1 h3 hp hm i) bound
  have : ∀ᵐ x ∂limitChartJoint p L c bound, g x ∈ P1785.Raw (P1785.term c b i) i :=
    (ae_map_iff (measurable_limitJointAt p F L hp c).aemeasurable (hg (P1785.measurable_raw _ i))).2 hz
  exact this.mono fun x hx => P1785.rec_of_raw hx

/-- Facts and areas of the root on the record of one block, in any units. -/
theorem record_facts (g1 : Gap1) (g2 : Gap2) (g3 : Gap3) (g4 : Gap4) (g5 : Gap5) (h1 : S48.TreeExists)
    (h3 : S48.FanTheorem) (hd : L7_15_dense_actual) (hp : IsBlockExtraction p F L) {c : FiniteChartCode} (hc : c.Separable)
    (b : Fin c.blocks) {r : ℝ} (hr : 0 < r) : ∀ᵐ w ∂recordLaw p L c b r, ∀ i, Facts i w.1.1 (w.1.2 i) (w.2 i) ∧
      nodeArea (w.2 i []) = (w.1.1.1 i).2.1 := by
  have hm := P1289.FiniteReaders_of P967.readout_borel P967.cut_borel P505.FiniteFanRealization_of Ω p F L hp c hc
  refine P1786.ae_record hp c b hr ?_
  filter_upwards [facts_ae g1 g2 g3 g4 g5 h1 h3 hd hp hc b, P1295.limit_root (b := b) hp hm] with x a1 a2 i
  refine ⟨(a1 i).moved hr, ?_⟩
  change nodeArea (convertTree r (normalTree _ _) []) = _
  rw [P1783.area_convert, P1783.area_normal, a2 i]
  rfl

/-- Two entries with the same payload and mode, both with all facts, and roots of the same shape. -/
theorem Facts.equal {i : ℕ} {u : BlockPayload} {e : EntryMode} {T T' : S12.PrimaryInput} (h : Facts i u e T) (h' : Facts i u e T')
    (h0 : nodeShape (T []) = nodeShape (T' [])) : ∀ a, a ≠ [] → T a = T' a := by
  cases he : e.1 with
  | true => exact fun a ha => (h.fresh he a ha).symm.trans (h'.fresh he a ha)
  | false => exact below_unique (h.plain he) (h'.plain he) (h.reg he) (h'.reg he) (h.link he) (h'.link he) (h.ties he) (h.spread he) h0

/-- One surface: equal trees below the root. -/
theorem copies_equal (g1 : Gap1) (g2 : Gap2) (g3 : Gap3) (g4 : Gap4) (g5 : Gap5) (h1 : S48.TreeExists)
    (h3 : S48.FanTheorem) (hd : L7_15_dense_actual) (hp : IsBlockExtraction p F L) {c : FiniteChartCode} (hc : c.Separable)
    (b : Fin c.blocks) (i : ℕ) {μ : Measure (BlockJoint c)} (hμ : μ ≪ jointEnvelope p L c) {ρ} (hρ : LocalJoining μ (localInput c b) ρ) :
    ∀ᵐ v ∂ρ, ∀ a, a ≠ [] → continuation c b i v.1 a = continuation c b i v.2 a := by
  filter_upwards [P1295.joining_both hμ hρ (facts_ae g1 g2 g3 g4 g5 h1 h3 hd hp hc b),
    P1295.joining_both hμ hρ (root_ae h1 h3 hp hc b i), hρ.2.2.2] with v a1 a2 ho
  have f := a1.1 i
  have k := a2.1
  rw [ho] at f k
  exact f.equal (a1.2 i) (k.unique a2.2)
end Assembly

/-! ### The goals -/

/-- `P559.Gap5` as typed; no open piece. -/
theorem Gap5_plan (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P559.Gap5 := by
  intro _ _ _ Ω _ p F L hp c hc b i μ _ hac ρ hρ
  filter_upwards [P1295.joining_both hac hρ (root_ae h1 h3 hp hc b i), hρ.2.2.2] with v a ho
  have k := a.1
  rw [ho] at k
  exact k.unique a.2

/-- `P559.Gap6` as typed. -/
theorem Gap6_plan (g1 : CriticalFK.P1825.Gap1) (g2 : CriticalFK.P1825.Gap2) (g3 : CriticalFK.P1825.Gap3)
    (g4 : CriticalFK.P1825.Gap4) (g5 : CriticalFK.P1825.Gap5)
    (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P559.Gap6 := by
  intro _ hd _ Ω _ p F L hp c hc b i μ _ hac ρ hρ
  filter_upwards [copies_equal g1 g2 g3 g4 g5 h1 h3 hd hp hc b i hac hρ] with v h a ha
  rw [h a ha]

/-- `P559.Gap7` as typed. -/
theorem Gap7_plan (g1 : CriticalFK.P1825.Gap1) (g2 : CriticalFK.P1825.Gap2) (g3 : CriticalFK.P1825.Gap3)
    (g4 : CriticalFK.P1825.Gap4) (g5 : CriticalFK.P1825.Gap5)
    (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P559.Gap7 := by
  intro _ hd _ _ Ω _ p F L hp c hc b i μ _ hac ρ hρ
  have hm := P1289.FiniteReaders_of P967.readout_borel P967.cut_borel P505.FiniteFanRealization_of Ω p F L hp c hc
  filter_upwards [copies_equal g1 g2 g3 g4 g5 h1 h3 hd hp hc b i hac hρ,
    P1295.joining_both hac hρ (P1295.limit_root (b := b) hp hm), hρ.2.2.2] with v h h0 ho a
  by_cases ha : a = []
  · rw [ha, h0.1 i, h0.2 i]
    exact congrArg (fun y : BlockPayload × (ℕ → EntryMode) => (y.1.1 i).2.1) ho
  · rw [h a ha]

/-- `P887.Gap9` as typed. -/
theorem Gap9_plan (g1 : CriticalFK.P1825.Gap1) (g2 : CriticalFK.P1825.Gap2) (g3 : CriticalFK.P1825.Gap3)
    (g4 : CriticalFK.P1825.Gap4) (g5 : CriticalFK.P1825.Gap5)
    (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hd : CriticalFK.I01.L7_15_dense_actual) :
    CriticalFK.P887.Gap9 := by
  intro Ω Ω' _ _ p q F G L N hp hq c c' hc hc' b b' hs r s hr hs0 ρ hρ a1 a2 ho
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable (a1.ae_le (record_facts g1 g2 g3 g4 g5 h1 h3 hd hp hc b hr)),
    ae_of_ae_map measurable_snd.aemeasurable (a2.ae_le (record_facts g1 g2 g3 g4 g5 h1 h3 hd hq hc' b' hs0)), ho,
    P1785.Gap8_of h1 h3 Ω Ω' p q F G L N hp hq c c' hc hc' b b' hs r s hr hs0 ρ hρ a1 a2 ho] with v f1 f2 ho h0 i a ha
  have f := (f1 i).1
  rw [ho] at f
  rw [f.equal (f2 i).1 (h0 i) a ha]

/-- `P887.Gap10` as typed. -/
theorem Gap10_plan (g1 : CriticalFK.P1825.Gap1) (g2 : CriticalFK.P1825.Gap2) (g3 : CriticalFK.P1825.Gap3)
    (g4 : CriticalFK.P1825.Gap4) (g5 : CriticalFK.P1825.Gap5)
    (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hd : CriticalFK.I01.L7_15_dense_actual) :
    CriticalFK.P887.Gap10 := by
  intro Ω Ω' _ _ p q F G L N hp hq c c' hc hc' b b' hs r s hr hs0 ρ hρ a1 a2 ho
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable (a1.ae_le (record_facts g1 g2 g3 g4 g5 h1 h3 hd hp hc b hr)),
    ae_of_ae_map measurable_snd.aemeasurable (a2.ae_le (record_facts g1 g2 g3 g4 g5 h1 h3 hd hq hc' b' hs0)), ho,
    P1785.Gap8_of h1 h3 Ω Ω' p q F G L N hp hq c c' hc hc' b b' hs r s hr hs0 ρ hρ a1 a2 ho] with v f1 f2 ho h0 i a
  by_cases ha : a = []
  · rw [ha, (f1 i).2, (f2 i).2, ho]
  · have f := (f1 i).1
    rw [ho] at f
    rw [f.equal (f2 i).1 (h0 i) a ha]

#print axioms Gap5_plan
#print axioms Gap6_plan
#print axioms Gap7_plan
#print axioms Gap9_plan
#print axioms Gap10_plan
end CriticalFK.P1825
