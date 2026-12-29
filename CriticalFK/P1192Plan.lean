import CriticalFK.P1192Gap2
import CriticalFK.P1192Side

/-! PLAN of P1192: `P564.Gap4` with the corrected reading of the arc (`P1192.Gap4Fixed`), from seven
independent facts. The states at the two roots are done (`roots_converge`, `P1192Gap2.lean`; so there is no `Gap2`). All conditional laws, continuity arguments and the bookkeeping of the entries are
proved (`fixed_of_frames`, `starts_converge`, `entries_converge`). In every gap `Surely` is the probability
given ONE raw key along keys whose scales converge to s. "Supported" may leave out any null set of limit
scales: ties of jumps, jumps at a cutoff, labels at an end of an arc. A chart code without mass in the
limit has nothing to prove (take the empty set of scales). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical BoundedContinuousFunction ENNReal
namespace CriticalFK.P1192
open I01 P564

/-- BALANCED RINGS. The key contains the inner sides of the retained rings only; there `KeyTypical`
gives the claim. For a nuisance sweep the key has the moves alone. Given a ring with k outer sides the
inner number is k plus a sum of k geometric variables, tilted by the partition functions of the disk,
which are regular of polynomial order; so a deviation above P^(3/4) has probability at most
exp(-c sqrt P), and the limit scales bound the number of steps by C P log P and k by C P. Use
`S03.L3_2`, `S03.E3_3`, `S08.E5_1`, and the runs in `P529*.lean`, `P309*.lean`; the same estimate as in
`P564.Gap1` (P1189), but given one key. -/
def Gap1 : Prop :=
  OnScales fun p c bound s => Surely p c bound s fun j z =>
    SweepsBalanced c (p.finite j z.1) (p.scale j) z.2

/-- THE CHAIN. No limit: every sweep and terminal starts at a root, at the end of another piece of its caller,
or at the birth of its caller at a designated jump. The pieces cover the sphere, have disjoint step
intervals, and no triangle belongs to two of them (`finiteMosaicAdmissible`, `PiecesDisjoint`), so the
steps in front of a piece belong to earlier pieces; a time `.stop` is not allowed, so no caller is a survivor
behind its target. U is there to leave out designated jumps which no piece continues. The port
signature of the code fixes which designated jumps are the same step (`P866.Gap2`, P1517, asks for the order
of the pieces, their mothers and freshness from the code: look there first). That a root is named by the
chart is part of `Linked`; it follows from the address of the request. Steps without a triangle are
uncovered; they fit between two pieces only for codes without mass in the limit. Use the chains of
`P865*.lean`, `P866*.lean` and `P1118*.lean`. -/
def Gap3 : Prop := OnScales fun p c bound s => Chained p c bound s

/-- ONE PIECE. If the state before a sweep or a designated jump converges, the state after it converges.
Sweep: the word of its moves is in the key; the new slots and what is left of the old arc on both sides are
the running infima of the side path, continuous at typical paths (`S08.P5_11a`, StrictSwallow, and
`S09.P5_17`). Bridge: its size is a first coordinate; its side is the same on all realizations of the code
(`side_eq`, proved in `P1192Side.lean`); what follows from the key holds surely (`surely_of_key`), and a strict
inequality for the limit scales comes from `positive_limit` (`P1192Transfer.lean`); a bridge
on the right makes an old slot active (`P1192.example` in `P1192Repair.lean`), which `PointNear` leaves out.
Ring: the outer numbers of its chunks add up, the inner side is equal in the limit. The target stays in
the survivor, so the arc keeps a positive length. Slots: `P1232Slots.lean`, `P1230Slots.lean`,
`P656Slots.lean`. -/
def Gap4 : Prop :=
  OnScales fun p c bound s => ∀ t, Moves c t → PointConverges p c bound s (beforePoint c t) →
    PointConverges p c bound s (afterPoint c t)

/-- BIRTH AND STOP. Two readings of one state. (a) The child of a designated jump: behind a ring it is
fresh; behind a bridge it is fresh if no old slot was swallowed and otherwise has one arc of the old rim
(`detachedCaller`); which case holds, and the arc, follow from the state before the jump and the size of the
bridge, for typical s. (b) The entry of a terminal: fresh with its own root if nothing was peeled, else rooted
at the active slot (`pointedDisk`, `P656Slots.lean`, `P1302Borel.lean`); the labels of old slots are their
places in `PointNear`, all others are 1; every slot carries a label almost surely, so the two ends in
`fixedExtra` are the ends of the arc. The direction is not asked. -/
def Gap5 : Prop :=
  OnScales fun p c bound s =>
    (∀ t b, BornAt p c bound s t b → PointConverges p c bound s (beforePoint c t) →
      PointConverges p c bound s (birthPoint b)) ∧
    ∀ t a u, requestAt c t = some (.terminal a u) → PointConverges p c bound s (beforePoint c t) →
      EntryConverges p c bound s (terminalRead c t)

/-- DISKS OF THE SWEEPS OF ONE BLOCK, ranked by perimeter. All rings of these sweeps are in the key, with
their inner sides. The jumps of the limit paths are different and there are infinitely many, so entry number i
belongs to one jump, whose time, side and size converge; the state in front of it is as in `Gap4` at a
time inside of a sweep, its child as in `Gap5` (a). Use `S09.P5_17`, `S03.U3_fresh`,
`P656Frame.lean`. -/
def Gap6 : Prop :=
  OnScales fun p c bound s => SweepStarts p c bound s → ∀ (b : Fin c.blocks) i,
    (compiledLayout c b).terminals.length ≤ i → EntryConverges p c bound s (cutRead c (some b) i)

/-- DISKS OF ONE SWEEP OUTSIDE OF THE BLOCKS, ranked by perimeter. The same as `Gap6` for one sweep, but the
inner sides are not in the key; the hypothesis of balanced rings replaces them, so ranks and perimeters
are those of the jumps of the word. -/
def Gap7 : Prop :=
  OnScales fun p c bound s => SweepStarts p c bound s →
    (Surely p c bound s fun j z => SweepsBalanced c (p.finite j z.1) (p.scale j) z.2) →
    ∀ i a u v, requestAt c i.unpair.1 = some (.sweep a u v) → (¬ ∃ g ∈ c.groups, i.unpair.1 ∈ g) →
      EntryConverges p c bound s (cutRead c none i)

/-- LABELS AND COINS. Joint limit law of the labels of all living pools and of the directions of all entries,
given one key. The key contains the places of the marked labels (they converge, and are different for
typical s) and says which earlier labels were not eligible; so the other labels are independent, uniform
on the rim or on the complement of an arc, which gives no atoms and density in [0,1]. Different positive
disks lie in different loops, whose coins are fair and independent of the key and of the labels; entries of
one caller show the same coin, both sides of the central ring show the coin of the central loop, entries
which are not positive show 0. Seeds with different names are independent: `P562Records.lean`,
`P563*.lean`, `P659Directions.lean`, `P659FaceCoins.lean`, `P659RootCoin.lean`; `S03.U3_fresh`.
Without keys along s take any such law. -/
def Gap8 : Prop := OnScales fun p c bound s => ∃ ρ : Measure World, PoolLaw p c bound s ρ

/-- **The corrected statement from the seven gaps.** -/
theorem Gap4Fixed_plan (hr : CriticalFK.I01.BlockReadoutBorel) (hcb : CriticalFK.I01.ChartCutBorel)
    (hmf : CriticalFK.I01.ChartMarkingFinite) (h1 : Gap1) (h3 : Gap3) (h4 : Gap4) (h5 : Gap5) (h6 : Gap6) (h7 : Gap7) (h8 : Gap8) :
    Gap4Fixed := by
  intro Ω _ p F L h c hc bound
  obtain ⟨s1,a1,b1⟩ := h1 Ω p F L h c hc bound
  obtain ⟨s2,a2,b2⟩ := roots_converge ⟨hr,hcb,hmf⟩ Ω p F L h c hc bound
  obtain ⟨s3,a3,b3⟩ := h3 Ω p F L h c hc bound
  obtain ⟨s4,a4,b4⟩ := h4 Ω p F L h c hc bound
  obtain ⟨s5,a5,b5⟩ := h5 Ω p F L h c hc bound
  obtain ⟨s6,a6,b6⟩ := h6 Ω p F L h c hc bound
  obtain ⟨s7,a7,b7⟩ := h7 Ω p F L h c hc bound
  obtain ⟨s8,a8,b8⟩ := h8 Ω p F L h c hc bound
  refine ⟨{s | s ∈ s1 ∧ s ∈ s2 ∧ s ∈ s3 ∧ s ∈ s4 ∧ s ∈ s5 ∧ s ∈ s6 ∧ s ∈ s7 ∧ s ∈ s8},?_,?_⟩
  · filter_upwards [a1, a2, a3, a4, a5, a6, a7, a8] with s c1 c2 c3 c4 c5 c6 c7 c8
    exact ⟨c1,c2,c3,c4,c5,c6,c7,c8⟩
  rintro s ⟨c1,c2,c3,c4,c5,c6,c7,c8⟩
  by_cases hk : ∃ κ, AlongKeys p c bound s κ
  swap
  · exact fixed_of_empty hk
  obtain ⟨κ,hκ⟩ := hk
  have hreal := realized_of_keys (fun j => (hmf Ω p h.1 c bound j).1) hκ
  have hst := starts_converge (b2 s c2 [] (.inl rfl)) (b2 s c2 [0] (.inr rfl)) (b3 s c3) (b4 s c4) (b5 s c5).1
  have hent := entries_converge hreal hst (b5 s c5).2 (b6 s c6) (fun hs => b7 s c7 hs (b1 s c1))
  choose G hG hL using hent
  obtain ⟨ρ,hρ⟩ := b8 s c8
  obtain ⟨-,-,hfin,-⟩ := h.2.2.2.2.2 c bound
  exact fixed_of_frames hfin (fun j => (h.1.1.2.1 j).2.1) hcb
    (fun j => headerAt_measurable hcb (h.1.1.2.1 j).2.1 c) hG hL hρ hκ

/-- After the repair of `P564.entryExtra` the hypothesis is `rfl` and the
corrected statement is the old constant. -/
theorem Gap4_of_fixed (h : CriticalFK.P564.entryExtra = fixedExtra) (hG : Gap4Fixed) :
    CriticalFK.P564.Gap4 := by
  have e : ∀ P x, scaleHeader P x = fixedScale P x := fun P x => by
    simp only [scaleHeader, fixedScale, h]
  intro Ω _ p F L hp c hc bound
  obtain ⟨S,h1,h2⟩ := hG Ω p F L hp c hc bound
  refine ⟨S,h1,fun s hs => ?_⟩
  obtain ⟨q,q1,q2,q3⟩ := h2 s hs
  refine ⟨q,q1,q2,fun a ha f => ?_⟩
  simp only [e]
  exact q3 a ha f

/-- The repaired text of `P564.entryExtra` is installed. -/
theorem extra_same : CriticalFK.P564.entryExtra = fixedExtra := rfl

/-- THE PLAN. -/
theorem Gap4_plan (hr : CriticalFK.I01.BlockReadoutBorel) (hcb : CriticalFK.I01.ChartCutBorel)
    (hmf : CriticalFK.I01.ChartMarkingFinite) (h1 : Gap1) (h3 : Gap3) (h4 : Gap4) (h5 : Gap5) (h6 : Gap6) (h7 : Gap7) (h8 : Gap8) :
    CriticalFK.P564.Gap4 :=
  Gap4_of_fixed extra_same (Gap4Fixed_plan hr hcb hmf h1 h3 h4 h5 h6 h7 h8)

#print axioms Gap4_plan
#print axioms Gap4Fixed_plan
#print axioms Gap4_of_fixed
end CriticalFK.P1192
