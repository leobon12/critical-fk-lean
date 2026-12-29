import CriticalFK.P1801Shadow

/-! P1801: PLAN for `P1629.Gap5`, second form (the witness of a row is corrected, K46). Every realization of the code is compared with ONE good sample. The class of a slot of a source
interface is its place among the ends of all interfaces (`Near`); two slots of one source interface at two realizations with the same class are twins (`Twin`, P1801Walk).
Proved: labels stand once and ends pass over (`plain_ae`), the class fixes consumer and type if two realizations walk in step (`eaten_of`, `shadow_of`), the direction (`direct_ae`),
the count of the branches and the assembly (`match_values`, `lifts_of`). Open: the four pieces below. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1801
open I01 P866

/-- The good sample has slots of every class, for every source interface (no consumer is mentioned). -/
def Filled (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) : Prop :=
  ∀ s ∈ prts c, s.2.1 = true → ∀ x' P' m', c.Realized x' P' m' → ∀ u' ∈ chartInterface x' P' c.key.requests m' s,
    ∃ u ∈ chartInterface x P c.key.requests m s, Near c s x P m u.2 x' P' m' u'.2

/-- EVERY SLOT HAS A MAKER (`Cover`), AND THE POSITION 0 OF A SOURCE PASSES OVER (`Zero`), P1801Walk; finite, no probability. `Cover`: a slot on the boundary of a caller when one of its operations begins, or on the
rim of a known caller, is a label of a source interface. Induction on the address, inside on the step. Roots: the central slices go from `.start` to `.stop` without a gap (`NormalQ.central`, `P1648.central_read`,
`P1646.Gap5_of`). Child behind a ring: the same with the inner sides of all slices (`NormalQ.chains`, `P1648.face_read`). Child of a bridge: the bridge is designated (`P1805.first_born`), its slots stand on the parent at this step
(`P1649.child_rel`): they are old, or an earlier operation made them, because no step is left out (`Gapless`, second half of `Steady`; `P866.slot_between`; outputs: `P1804.sweep_slot`, `P1648.outer_one`). A bridge makes no slot.
`Zero`: a sweep shows the position 0 iff its last active slot is new; this slot is the head of the next operation (`P1802.head_zero`), so it is an end and `P1801.twin_end` applies. Outer side of a slice: the position 0 is left out iff
the base 0 lies in it, which holds for the first (left ring) or last (right ring) slice of `Slices` only. Inner sides, central slices: 0 is always there. -/
def Gap1 : Prop := OnStable fun c => P1629.Normal c → Steady c → Cover c ∧ Zero c

/-- TWO REALIZATIONS WALK IN STEP (`Walk`, P1801Walk); finite. When an operation of a caller begins, twins stand on the same side, and above the same ends; on the rims the same, in the order of the places. Take the induction hypothesis
with BOTH orders against ends (below and above). Outside on the address, inside on the operations in the order of `SameWalk.order` (`P1803Side.prior`, `P1800Order`). Rim → start: the source is the head of the first operation, the target the last
label of the left port of the terminal; both are ends, in a source interface by `Cover`, so `end_twin` gives their partners; places: `P1649.Start`, `P1793.dep_left`, `dep_right`. One operation: a sweep eats on each side down to the last label of its port,
a bridge down to the paired slot, a ring slice eats the active slot only (`gone_at`, `above`, `P1647.bridge_eats`); so a slot stays iff it is below this end, and the hypothesis passes this over. New slots stand above the old ones, by the position in
their port (`P1804.sweep_slot`, `outer_slot`), slices by `SameWalk.ring`. Bridge → rim of the child: slots strictly between active and paired slot (`P1649.child_rel`, `P1804.birth_same`); behind a ring: inner sides, read backwards, slot 0 alone
(`P1804Start.ring_place`, `central_place`). Two slots of ONE class may change their order, so nothing is claimed for them. -/
def Gap2 : Prop := OnStable fun c => P1629.Normal c → Steady c → (∀ x P m, c.Realized x P m → OnceAll c x P m) → Cover c → Walk c

/-- THE GOOD SAMPLE HAS EVERY CLASS (`Filled`), almost surely. If the slot is an end: `match_ex`, `match_near`. Otherwise it stands between two ends which follow each other in the source. Their distance at the good sample is constant or tends to infinity
(`P1338.Good.sharp`; `P965.Gap4_of`). If it tends to infinity, or is a constant ≥ 2, there is a slot between them. So let it be 1 from some size on; show that they are neighbours at EVERY realization. Follow the two slots down as long as one bridge takes both.
(a) One is the active or paired slot of a bridge and the other is on the rim of the child, at its place 0 or its last place: allowed are the source 0 of a child which is not fresh, and the first and last slot of a fresh disk retained at birth; both hold always. Else
an end of the child would stand near the place 0 or the last place: no, by `P1338.Good.free` (the source of a fresh caller is free), `Good.lows_sp`, `Good.low_zero`. (b) Both are eaten by operations of one caller: on one side they are the lowest eaten
slot and the next active slot (always neighbours), two different least lengths are far apart (`Good.lows_sp`); across source or target: `Good.no_one`, `left_two`, `right_two`; target and lowest slot of the right port of a terminal are always neighbours.
(c) Ends of slices are free (their marks: `P1681`, `P1338.Good.ring`). Compare `P1338Runs`, `source_seenT` (P1684Final). -/
def Gap3 : Prop := AtStable Filled

/-- EQUAL VALUES ARE NOT ACCIDENTAL (`Honest`). It holds at EVERY realization, no probability is needed; so prove it for all and use it at the good sample. Take two common slots and follow the difference δ of their places from rim to rim
(`P1805.place_step`, `jump`; last step `P1793.dep_left`, `dep_right`, `dep_move`, `consumer_dep`). On the rim number i, of perimeter R_i, δ changes by + R_i, - R_i or 0, according to `before the source` of the two slots; before a change + R_i it is negative, after it
positive, and conversely; so the changes alternate in sign. The perimeters decrease strictly (`k + 2 ≤ side` in `child_rel`), so an alternating sum with at least one term is not 0 and has the sign of its first term. Hence: equal values iff the same type, and
the value is monotone along the source, which gives the clause on the slots between. For another realization the types pass over by `Shadow`. Positions 0: the slot 0 of a ring is one more change by R_0 before the first rim; the active slot, if it comes from the other
side, is one more change by the number of eaten slots, which is smaller than the perimeter. If all consumer positions are 0 the value is ± the position in the source, and the slots are ends. -/
def Gap4 : Prop := AtStable fun c x P m => Shadow c → Plain c → Honest c x P m

/-- **`P1629.Gap5`** from the four pieces. -/
theorem Gap5_plan (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) (h1 : CriticalFK.P1801.Gap1) (h2 : CriticalFK.P1801.Gap2)
    (h3 : CriticalFK.P1801.Gap3) (h4 : CriticalFK.P1801.Gap4) : CriticalFK.P1629.Gap5 := by
  intro Ω _ p hp hm
  filter_upwards [h1 Ω p hp hm, h2 Ω p hp hm, h3 Ω p hp hm, h4 Ω p hp hm, direct_ae hT hF Ω p hp hm, plain_ae hT hF Ω p hp hm] with ω a1 a2 a3 a4 a5 a6
  filter_upwards [a1, a2, a3, a4, a5, a6] with m b1 b2 b3 b4 b5 b6 c hc hn hs
  obtain ⟨hP, hR, hO⟩ := b6 c hc hn hs
  obtain ⟨hC, hZ⟩ := b1 c hc hn hs
  have hW := b2 c hc hn hs hO hC
  have hSh := shadow_of hs hO hW hZ
  obtain ⟨j, k1, k2, k3, k4⟩ := (hc.and ((b3 c hc hn hs).and ((b4 c hc hn hs).and (b5 c hc hn hs)))).exists
  refine lifts_change (lifts_of k1 hs hSh hP hR ?_ (k3 hSh hP) k4)
  intro s t hp x' P' m' hx' y' hy'
  obtain ⟨g1, g2, -⟩ := mem_comm.1 hy'
  obtain ⟨u, hu, hN⟩ := k2 s (ports_mem hp (port_lt g1) (port_lt g2)).1 hp.source x' P' m' hx' _ g1
  obtain ⟨b, hb⟩ := eaten_of hs hO hW hC s t hp x' P' m' _ _ _ hx' k1 y' hy' u hu hN.symm
  exact ⟨(u, (u.1, b)), mem_comm.2 ⟨hu, hb, rfl⟩, hN⟩

end CriticalFK.P1801
#print axioms CriticalFK.P1801.Gap5_plan
